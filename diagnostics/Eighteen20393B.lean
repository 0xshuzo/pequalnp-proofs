import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20393_aux.Donor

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

abbrev W := BitVec 126

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 63 := ((x >>> 63) &&& ~~~x).setWidth 63

def cuts (ws : List W) : BitVec 63 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 63) ++ (0 : BitVec 63)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def limbs (hi lo : Nat) : W := BitVec.ofNat 126 (hi * 2^64 + lo)

def rawInputs : List W :=
  [(limbs 0x1ff00 0x4924924924924924), (limbs 0x3fe0000003fe0000 0x241209048241209), (limbs 0x1ff007fc000000 0x1088442211088442), (limbs 0xff8000000ff 0xa412090482412090), (limbs 0xffffffe0000 0x100804020100804), (limbs 0x1ffff 0x80c06030180c0603), (limbs 0x1ff00000000000 0xe070381c0e07038), (limbs 0x3fe0000000000000 0x70381c0e070381c0)]

def inputs : List W :=
  [(limbs 0x1ffff 0x80c06030180c0603), (limbs 0xffffffe0000 0x100804020100804), (limbs 0x1ff00000000000 0xe070381c0e07038), (limbs 0x3fe0000000000000 0x70381c0e070381c0), (limbs 0x3fe0000003fe0000 0x241209048241209), (limbs 0x1ff007fc000000 0x1088442211088442), (limbs 0xff8000000ff 0xa412090482412090), (limbs 0x1ff00 0x4924924924924924)]

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 63) (w : W) : Prop :=
  w.getLsbD (63 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 63) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (63 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (63 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 63, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 63) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 126 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 63)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 126 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 126) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 126) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 126, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 126 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 126) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

def tryStep (next : ℕ → List W → Bool) (extra : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a,b,r) => dispatch extra next a b r)

theorem step_complete {k extra : ℕ} {ws : List W} (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps goal (k+1) ws.toFinset)
    (next : ℕ → List W → Bool)
    (child : ∀ l e, l.Nodup → e + l.length = k + 1 → live basicOps goal k l.toFinset → next e l = true) :
    tryStep next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · simp [tryStep, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps goal k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hl)
      exact child _ _ hnd (by simp; omega) hl
    simp only [tryStep, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

inductive ReplayTree where
  | nil
  | node (left : ReplayTree) (key : List W) (right : ReplayTree)
open ReplayTree

def ReplayTree.all (f : List W → Bool) : ReplayTree → Bool
  | nil => true
  | node l w r => l.all f && f w && r.all f

def ReplayTree.find (key : List W) : ReplayTree → Bool
  | nil => false
  | node l w r => if key == w then true else if key < w then l.find key else r.find key

theorem find_valid {f : List W → Bool} {key : List W} (t : ReplayTree) (h : t.all f = true)
    (hm : t.find key = true) : f key = true := by
  induction t with
  | nil => simp [ReplayTree.find] at hm
  | node l w r il ir =>
    simp only [ReplayTree.all, Bool.and_eq_true] at h
    simp only [ReplayTree.find] at hm
    split at hm
    · rename_i heq
      exact (eq_of_beq heq) ▸ h.1.2
    · split at hm
      · exact il h.1.1 hm
      · exact ir h.2 hm

def ins (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def sortedW : List W → List W
  | [] => []
  | x :: xs => ins x (sortedW xs)

theorem ins_perm (x : W) (l : List W) : (ins x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [ins]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

theorem sorted_perm (l : List W) : (sortedW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x _).trans (ih.cons x)


def missed (t : ReplayTree) (_ : ℕ) (l : List W) : Bool := !(t.find (sortedW l))

def blocked (k : ℕ) (t : ReplayTree) (l : List W) : Bool :=
  !(tryStep (missed t) (k+2-l.length) l)

def sound (k : ℕ) (t : ReplayTree) : Prop :=
  ∀ l : List W, t.find l = true → l.Nodup → ¬live basicOps goal k l.toFinset

theorem empty_sound (k : ℕ) : sound k nil := by
  intro l h
  cases h

theorem layer_sound {k : ℕ} {prev curr : ReplayTree} (hp : sound k prev)
    (hc : curr.all (blocked k prev) = true) : sound (k+1) curr := by
  intro l hm hn hl
  have len := live_card hl
  rw [List.toFinset_card_of_nodup hn] at len
  have h := step_complete hn (by omega : k+2-l.length+l.length = k+2) hl (missed prev) (by
    intro xs e nd room liveX
    unfold missed
    cases hh : prev.find (sortedW xs) with
    | false => rfl
    | true =>
      have perm := sorted_perm xs
      exact False.elim (hp _ hh (perm.nodup_iff.mpr nd) (by simpa only [List.toFinset_eq_of_perm _ _ perm] using liveX)))
  have hb := find_valid curr hc hm
  simp [blocked,h] at hb
def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (13714 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) :=
  [(3, 1), (0, 1), (1, 0), (2, 0), (3, 0), (2, 2), (1, 3)]

def negL : List (Fin 4 × Fin 4) :=
  [(1, 1), (2, 1), (0, 0), (1, 2), (3, 2), (0, 2), (2, 3), (3, 3), (0, 3)]

def samp (k : Fin 126) : Fin 4 × Fin 4 :=
  if k.val < 63 then negL.getD (k.val % 9) (0, 0) else posL.getD ((k.val - 63) / 9) (0, 0)

theorem input_rows : ∀ k : Fin 126,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 126, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 126) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  have h : rawInputs.all (fun w => decide (w ∈ inputs)) = true := by decide +kernel
  exact .inr (.inr (List.mem_toFinset.mpr (of_decide_eq_true (List.all_eq_true.mp h u hu))))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

abbrev n := ReplayTree.node
abbrev z := ReplayTree.nil
def Aa : W := 0x0
def Ab : W := 0x40201008040201
def Ci : W := 0x80402010080402
def Ep : W := 0x100804020100804
def FO : W := 0x201008040201008
def Ga : W := 0x402010080402010
def Gl : W := 0x804020100804020
def Gw : W := 0x1008040201008040
def GH : W := 0x2010080402010080
def GS : W := 0x28140a05028140a0
def Ac : W := 0x4020100804020100
def An : W := 0x4422110884422110
def Ay : W := 0xff8000000000000000
def AJ : W := (limbs 0x1ff00 0x0)
def AU : W := (limbs 0x1ff00 0x100804020100804)
def Bf : W := (limbs 0x1ff00 0x804020100804020)
def Bq : W := (limbs 0x1ff00 0x4020100804020100)
def BB : W := (limbs 0x1ff00 0x4924924924924924)
def BM : W := (limbs 0x1ff00 0x4b2592c964b2592c)
def BX : W := (limbs 0x1ff00 0x4d269349a4d26934)
def Cj : W := (limbs 0x1ff00 0x592c964b2592c964)
def Cu : W := (limbs 0x1ff00 0x69349a4d269349a4)
def CF : W := (limbs 0x1ffff 0x8000000000000000)
def CQ : W := (limbs 0x1ffff 0x80c06030180c0603)
def Db : W := (limbs 0x1ffff 0x82c160b0582c160b)
def Dm : W := (limbs 0x1ffff 0x90c86432190c8643)
def Dx : W := (limbs 0x1ffff 0xc924924924924924)
def DI : W := (limbs 0x1ffff 0xc9e4f2793c9e4f27)
def DT : W := (limbs 0x3fe0000 0x0)
def Ee : W := (limbs 0x3ffff00 0x0)
def Eq : W := (limbs 0x3ffff00 0x4924924924924924)
def EB : W := (limbs 0x3ffffff 0x80c06030180c0603)
def EM : W := (limbs 0x7fc000000 0x0)
def EX : W := (limbs 0x7fc01ff00 0x0)
def Fi : W := (limbs 0x7fc01ff00 0x4924924924924924)
def Ft : W := (limbs 0x7fc01ffff 0x80c06030180c0603)
def FE : W := (limbs 0xff800000000 0x0)
def FL : W := (limbs 0xff8000000ff 0x8000000000000000)
def FM : W := (limbs 0xff8000000ff 0xa412090482412090)
def FN : W := (limbs 0xff8000000ff 0xa6130984c2613098)
def FP : W := (limbs 0xff8000000ff 0xac160b0582c160b0)
def FQ : W := (limbs 0xff8000000ff 0xb41a0d068341a0d0)
def FR : W := (limbs 0xff8000000ff 0xe432190c86432190)
def FT : W := (limbs 0xff80001ff00 0x4924924924924924)
def FU : W := (limbs 0xff80001ffff 0x8000000000000000)
def FV : W := (limbs 0xff80001ffff 0x80c06030180c0603)
def FW : W := (limbs 0xff80001ffff 0xa412090482412090)
def FX : W := (limbs 0xff80001ffff 0xa4d269349a4d2693)
def FY : W := (limbs 0xff80001ffff 0xac160b0582c160b0)
def FZ : W := (limbs 0xff80001ffff 0xe432190c86432190)
def Gb : W := (limbs 0xff80001ffff 0xed369b4da6d369b4)
def Gc : W := (limbs 0xff803fe00ff 0xa412090482412090)
def Gd : W := (limbs 0xff803ffffff 0xa412090482412090)
def Ge : W := (limbs 0xffffc0000ff 0xa412090482412090)
def Gf : W := (limbs 0xffffc01ffff 0xa412090482412090)
def Gg : W := (limbs 0xffffffe0000 0x100804020100804)
def Gh : W := (limbs 0xffffffe0000 0x904824120904824)
def Gi : W := (limbs 0xffffffe0000 0x4120904824120904)
def Gj : W := (limbs 0xffffffe00ff 0x8100804020100804)
def Gk : W := (limbs 0xffffffe00ff 0xa5128944a2512894)
def Gm : W := (limbs 0xfffffffff00 0x100804020100804)
def Gn : W := (limbs 0xfffffffff00 0x904824120904824)
def Go : W := (limbs 0xfffffffff00 0x4120904824120904)
def Gp : W := (limbs 0xfffffffff00 0x4924924924924924)
def Gq : W := (limbs 0xfffffffffff 0x8100804020100804)
def Gr : W := (limbs 0xfffffffffff 0x81c0e070381c0e07)
def Gs : W := (limbs 0xfffffffffff 0xc924924924924924)
def Gt : W := (limbs 0xfffffffffff 0xc9e4f2793c9e4f27)
def Gu : W := (limbs 0xfffffffffff 0xed369b4da6d369b4)
def Gv : W := (limbs 0x1ff00000000000 0x0)
def Gx : W := (limbs 0x1ff00000000000 0x201008040201008)
def Gy : W := (limbs 0x1ff00000000000 0x402010080402010)
def Gz : W := (limbs 0x1ff00000000000 0x804020100804020)
def GA : W := (limbs 0x1ff00000000000 0xe070381c0e07038)
def GB : W := (limbs 0x1ff00000000000 0xe472391c8e47239)
def GC : W := (limbs 0x1ff00000000000 0xf0783c1e0f0783c)
def GD : W := (limbs 0x1ff00000000000 0x2e170b85c2e170b8)
def GE : W := (limbs 0x1ff00000000000 0x4e271389c4e27138)
def GF : W := (limbs 0x1ff000000000ff 0x8000000000000000)
def GG : W := (limbs 0x1ff000000000ff 0x8e070381c0e07038)
def GI : W := (limbs 0x1ff0000001ff00 0x0)
def GJ : W := (limbs 0x1ff0000001ff00 0x100804020100804)
def GK : W := (limbs 0x1ff0000001ff00 0x201008040201008)
def replayWordGL : W := (limbs 0x1ff0000001ff00 0x402010080402010)
def GM : W := (limbs 0x1ff0000001ff00 0xe070381c0e07038)
def GN : W := (limbs 0x1ff0000001ff00 0xf0783c1e0f0783c)
def GO : W := (limbs 0x1ff0000001ff00 0x4020100804020100)
def GP : W := (limbs 0x1ff0000001ff00 0x4924924924924924)
def GQ : W := (limbs 0x1ff0000001ff00 0x4b2592c964b2592c)
def GR : W := (limbs 0x1ff0000001ff00 0x4d269349a4d26934)
def GT : W := (limbs 0x1ff0000001ff00 0x4e271389c4e27138)
def GU : W := (limbs 0x1ff0000001ff00 0x4f2793c9e4f2793c)
def GV : W := (limbs 0x1ff0000001ff00 0x6f379bcde6f379bc)
def GW : W := (limbs 0x1ff0000001ffff 0x8000000000000000)
def GX : W := (limbs 0x1ff0000001ffff 0x80c06030180c0603)
def GY : W := (limbs 0x1ff0000001ffff 0x8e070381c0e07038)
def GZ : W := (limbs 0x1ff0000001ffff 0x8ec763b1d8ec763b)
def Ha : W := (limbs 0x1ff0000001ffff 0xc924924924924924)
def Hb : W := (limbs 0x1ff0000001ffff 0xcf2793c9e4f2793c)
def Hc : W := (limbs 0x1ff0000001ffff 0xcfe7f3f9fcfe7f3f)
def Ad : W := (limbs 0x1ff00003fe0000 0xe070381c0e07038)
def Ae : W := (limbs 0x1ff00003ffff00 0xe070381c0e07038)
def Af : W := (limbs 0x1ff00003ffff00 0x4f2793c9e4f2793c)
def Ag : W := (limbs 0x1ff007fc000000 0x0)
def Ah : W := (limbs 0x1ff007fc000000 0xe070381c0e07038)
def Ai : W := (limbs 0x1ff007fc000000 0x1088442211088442)
def Aj : W := (limbs 0x1ff007fc000000 0x10c86432190c8643)
def Ak : W := (limbs 0x1ff007fc000000 0x1e8f47a3d1e8f47a)
def Al : W := (limbs 0x1ff007fc000000 0x30984c26130984c2)
def Am : W := (limbs 0x1ff007fc000000 0x50a8542a150a8542)
def Ao : W := (limbs 0x1ff007fc0000ff 0x9088442211088442)
def Ap : W := (limbs 0x1ff007fc01ff00 0x0)
def Aq : W := (limbs 0x1ff007fc01ff00 0xe070381c0e07038)
def Ar : W := (limbs 0x1ff007fc01ff00 0x1088442211088442)
def As : W := (limbs 0x1ff007fc01ff00 0x4924924924924924)
def At : W := (limbs 0x1ff007fc01ff00 0x4f2793c9e4f2793c)
def Au : W := (limbs 0x1ff007fc01ff00 0x59acd66b359acd66)
def Av : W := (limbs 0x1ff007fc01ff00 0x5fafd7ebf5fafd7e)
def Aw : W := (limbs 0x1ff007fc01ffff 0x8000000000000000)
def Ax : W := (limbs 0x1ff007fc01ffff 0x80c06030180c0603)
def Az : W := (limbs 0x1ff007fc01ffff 0x9088442211088442)
def AA : W := (limbs 0x1ff007fc01ffff 0x90c86432190c8643)
def AB : W := (limbs 0x1ff007fc01ffff 0x9ecf67b3d9ecf67b)
def AC : W := (limbs 0x1ff007fc01ffff 0xd9ecf67b3d9ecf67)
def AD : W := (limbs 0x1ff007fc01ffff 0xdfeff7fbfdfeff7f)
def AE : W := (limbs 0x1ff007fffe0000 0x1088442211088442)
def AF : W := (limbs 0x1ff007ffffff00 0x1088442211088442)
def AG : W := (limbs 0x1ff007ffffffff 0x90c86432190c8643)
def AH : W := (limbs 0x1ffff800000000 0xe070381c0e07038)
def AI : W := (limbs 0x1ffff8000000ff 0x8000000000000000)
def AK : W := (limbs 0x1ffff8000000ff 0x8e070381c0e07038)
def AL : W := (limbs 0x1ffff8000000ff 0xa412090482412090)
def AM : W := (limbs 0x1ffff8000000ff 0xa6130984c2613098)
def AN : W := (limbs 0x1ffff8000000ff 0xac160b0582c160b0)
def AO : W := (limbs 0x1ffff8000000ff 0xae170b85c2e170b8)
def AP : W := (limbs 0x1ffff8000000ff 0xee371b8dc6e371b8)
def AQ : W := (limbs 0x1ffff80001ff00 0x4f2793c9e4f2793c)
def AR : W := (limbs 0x1ffff80001ffff 0xa412090482412090)
def AS : W := (limbs 0x1ffff80001ffff 0xa6130984c2613098)
def AT : W := (limbs 0x1ffff80001ffff 0xae170b85c2e170b8)
def AV : W := (limbs 0x1ffff80001ffff 0xaed76bb5daed76bb)
def AW : W := (limbs 0x1ffff80001ffff 0xe432190c86432190)
def AX : W := (limbs 0x1ffff80001ffff 0xed369b4da6d369b4)
def AY : W := (limbs 0x1ffff80001ffff 0xee371b8dc6e371b8)
def AZ : W := (limbs 0x1ffff80001ffff 0xef379bcde6f379bc)
def Ba : W := (limbs 0x1ffff803fe00ff 0xae170b85c2e170b8)
def Bb : W := (limbs 0x1ffffffc000000 0x1088442211088442)
def Bc : W := (limbs 0x1ffffffc0000ff 0xa412090482412090)
def Bd : W := (limbs 0x1ffffffc0000ff 0xae170b85c2e170b8)
def Be : W := (limbs 0x1ffffffc0000ff 0xb49a4d269349a4d2)
def Bg : W := (limbs 0x1ffffffc0000ff 0xbe9f4fa7d3e9f4fa)
def Bh : W := (limbs 0x1ffffffc01ffff 0x90c86432190c8643)
def Bi : W := (limbs 0x1ffffffc01ffff 0xa412090482412090)
def Bj : W := (limbs 0x1ffffffc01ffff 0xae170b85c2e170b8)
def Bk : W := (limbs 0x1ffffffc01ffff 0xb4da6d369b4da6d3)
def Bl : W := (limbs 0x1ffffffc01ffff 0xbedf6fb7dbedf6fb)
def Bm : W := (limbs 0x1ffffffffe0000 0x100804020100804)
def Bn : W := (limbs 0x1ffffffffe0000 0x904824120904824)
def Bo : W := (limbs 0x1ffffffffe0000 0xf0783c1e0f0783c)
def Bp : W := (limbs 0x1ffffffffe0000 0x1188c46231188c46)
def Br : W := (limbs 0x1ffffffffe00ff 0x8100804020100804)
def Bs : W := (limbs 0x1ffffffffe00ff 0xaf178bc5e2f178bc)
def Bt : W := (limbs 0x1fffffffffff00 0x100804020100804)
def Bu : W := (limbs 0x1fffffffffff00 0xf0783c1e0f0783c)
def Bv : W := (limbs 0x1fffffffffff00 0x4120904824120904)
def Bw : W := (limbs 0x1fffffffffff00 0x4924924924924924)
def Bx : W := (limbs 0x1fffffffffff00 0x4f2793c9e4f2793c)
def By : W := (limbs 0x1fffffffffff00 0x59acd66b359acd66)
def Bz : W := (limbs 0x1fffffffffffff 0x8100804020100804)
def BA : W := (limbs 0x1fffffffffffff 0x91c8e472391c8e47)
def BC : W := (limbs 0x1fffffffffffff 0xc924924924924924)
def BD : W := (limbs 0x1fffffffffffff 0xd9ecf67b3d9ecf67)
def BE : W := (limbs 0x1fffffffffffff 0xef379bcde6f379bc)
def BF : W := (limbs 0x3fe0000000000000 0x0)
def BG : W := (limbs 0x3fe0000000000000 0x1008040201008040)
def BH : W := (limbs 0x3fe0000000000000 0x2010080402010080)
def BI : W := (limbs 0x3fe0000000000000 0x4020100804020100)
def BJ : W := (limbs 0x3fe0000000000000 0x70381c0e070381c0)
def BK : W := (limbs 0x3fe0000000000000 0x70b85c2e170b85c2)
def BL : W := (limbs 0x3fe0000000000000 0x71389c4e271389c4)
def BN : W := (limbs 0x3fe0000000000000 0x743a1d0e8743a1d0)
def BO : W := (limbs 0x3fe0000000000000 0x783c1e0f0783c1e0)
def BP : W := (limbs 0x3fe00000000000ff 0x8000000000000000)
def BQ : W := (limbs 0x3fe00000000000ff 0xf0381c0e070381c0)
def BR : W := (limbs 0x3fe000000001ff00 0x0)
def BS : W := (limbs 0x3fe000000001ff00 0x100804020100804)
def BT : W := (limbs 0x3fe000000001ff00 0x804020100804020)
def BU : W := (limbs 0x3fe000000001ff00 0x1008040201008040)
def BV : W := (limbs 0x3fe000000001ff00 0x2010080402010080)
def BW : W := (limbs 0x3fe000000001ff00 0x4924924924924924)
def BY : W := (limbs 0x3fe000000001ff00 0x592c964b2592c964)
def BZ : W := (limbs 0x3fe000000001ff00 0x69349a4d269349a4)
def Ca : W := (limbs 0x3fe000000001ff00 0x70381c0e070381c0)
def Cb : W := (limbs 0x3fe000000001ff00 0x71389c4e271389c4)
def Cc : W := (limbs 0x3fe000000001ff00 0x783c1e0f0783c1e0)
def Cd : W := (limbs 0x3fe000000001ff00 0x793c9e4f2793c9e4)
def Ce : W := (limbs 0x3fe000000001ff00 0x7d3e9f4fa7d3e9f4)
def Cf : W := (limbs 0x3fe000000001ffff 0x8000000000000000)
def Cg : W := (limbs 0x3fe000000001ffff 0x80c06030180c0603)
def Ch : W := (limbs 0x3fe000000001ffff 0xc924924924924924)
def Ck : W := (limbs 0x3fe000000001ffff 0xf0381c0e070381c0)
def Cl : W := (limbs 0x3fe000000001ffff 0xf0f87c3e1f0f87c3)
def Cm : W := (limbs 0x3fe000000001ffff 0xf93c9e4f2793c9e4)
def Cn : W := (limbs 0x3fe000000001ffff 0xf9fcfe7f3f9fcfe7)
def Co : W := (limbs 0x3fe0000003fe0000 0x0)
def Cp : W := (limbs 0x3fe0000003fe0000 0x241209048241209)
def Cq : W := (limbs 0x3fe0000003fe0000 0x2c160b0582c160b)
def Cr : W := (limbs 0x3fe0000003fe0000 0x6432190c8643219)
def Cs : W := (limbs 0x3fe0000003fe0000 0xa45229148a45229)
def Ct : W := (limbs 0x3fe0000003fe0000 0x70381c0e070381c0)
def Cv : W := (limbs 0x3fe0000003fe0000 0x72793c9e4f2793c9)
def Cw : W := (limbs 0x3fe0000003fe00ff 0x8241209048241209)
def Cx : W := (limbs 0x3fe0000003ffff00 0x0)
def Cy : W := (limbs 0x3fe0000003ffff00 0x241209048241209)
def Cz : W := (limbs 0x3fe0000003ffff00 0x4924924924924924)
def CA : W := (limbs 0x3fe0000003ffff00 0x4b65b2d96cb65b2d)
def CB : W := (limbs 0x3fe0000003ffff00 0x70381c0e070381c0)
def CC : W := (limbs 0x3fe0000003ffff00 0x793c9e4f2793c9e4)
def CD : W := (limbs 0x3fe0000003ffff00 0x7b7dbedf6fb7dbed)
def CE : W := (limbs 0x3fe0000003ffffff 0x8000000000000000)
def CG : W := (limbs 0x3fe0000003ffffff 0x80c06030180c0603)
def CH : W := (limbs 0x3fe0000003ffffff 0x8241209048241209)
def CI : W := (limbs 0x3fe0000003ffffff 0x82c160b0582c160b)
def CJ : W := (limbs 0x3fe0000003ffffff 0xcbe5f2f97cbe5f2f)
def CK : W := (limbs 0x3fe0000003ffffff 0xf2f97cbe5f2f97cb)
def CL : W := (limbs 0x3fe0000003ffffff 0xfbfdfeff7fbfdfef)
def CM : W := (limbs 0x3fe00007fc000000 0x70381c0e070381c0)
def CN : W := (limbs 0x3fe00007fc01ff00 0x70381c0e070381c0)
def CO : W := (limbs 0x3fe00007fc01ff00 0x793c9e4f2793c9e4)
def CP : W := (limbs 0x3fe00007fffe0000 0x241209048241209)
def CR : W := (limbs 0x3fe00007ffffff00 0x241209048241209)
def CS : W := (limbs 0x3fe00007ffffffff 0x82c160b0582c160b)
def CT : W := (limbs 0x3fe00ff800000000 0x70381c0e070381c0)
def CU : W := (limbs 0x3fe00ff8000000ff 0x8000000000000000)
def CV : W := (limbs 0x3fe00ff8000000ff 0xa412090482412090)
def CW : W := (limbs 0x3fe00ff8000000ff 0xb41a0d068341a0d0)
def CX : W := (limbs 0x3fe00ff8000000ff 0xe432190c86432190)
def CY : W := (limbs 0x3fe00ff8000000ff 0xf0381c0e070381c0)
def CZ : W := (limbs 0x3fe00ff8000000ff 0xf43a1d0e8743a1d0)
def Da : W := (limbs 0x3fe00ff8000000ff 0xfc3e1f0f87c3e1f0)
def Dc : W := (limbs 0x3fe00ff80001ff00 0x793c9e4f2793c9e4)
def Dd : W := (limbs 0x3fe00ff80001ffff 0xa412090482412090)
def De : W := (limbs 0x3fe00ff80001ffff 0xac160b0582c160b0)
def Df : W := (limbs 0x3fe00ff80001ffff 0xb41a0d068341a0d0)
def Dg : W := (limbs 0x3fe00ff80001ffff 0xed369b4da6d369b4)
def Dh : W := (limbs 0x3fe00ff80001ffff 0xf43a1d0e8743a1d0)
def Di : W := (limbs 0x3fe00ff80001ffff 0xf4fa7d3e9f4fa7d3)
def Dj : W := (limbs 0x3fe00ff80001ffff 0xfc3e1f0f87c3e1f0)
def Dk : W := (limbs 0x3fe00ff80001ffff 0xfd3e9f4fa7d3e9f4)
def Dl : W := (limbs 0x3fe00ff803fe0000 0x241209048241209)
def Dn : W := (limbs 0x3fe00ff803fe00ff 0xa412090482412090)
def Do : W := (limbs 0x3fe00ff803fe00ff 0xa6532994ca653299)
def Dp : W := (limbs 0x3fe00ff803fe00ff 0xf43a1d0e8743a1d0)
def Dq : W := (limbs 0x3fe00ff803fe00ff 0xf67b3d9ecf67b3d9)
def Dr : W := (limbs 0x3fe00ff803ffffff 0x82c160b0582c160b)
def Ds : W := (limbs 0x3fe00ff803ffffff 0xa412090482412090)
def Dt : W := (limbs 0x3fe00ff803ffffff 0xa6d369b4da6d369b)
def Du : W := (limbs 0x3fe00ff803ffffff 0xf43a1d0e8743a1d0)
def Dv : W := (limbs 0x3fe00ff803ffffff 0xf6fb7dbedf6fb7db)
def Dw : W := (limbs 0x3fe00ffffc0000ff 0xf43a1d0e8743a1d0)
def Dy : W := (limbs 0x3fe00ffffffe0000 0x100804020100804)
def Dz : W := (limbs 0x3fe00ffffffe0000 0x341a0d068341a0d)
def DA : W := (limbs 0x3fe00ffffffe0000 0x4120904824120904)
def DB : W := (limbs 0x3fe00ffffffe0000 0x71389c4e271389c4)
def DC : W := (limbs 0x3fe00ffffffe00ff 0x8100804020100804)
def DD : W := (limbs 0x3fe00ffffffe00ff 0xf53a9d4ea753a9d4)
def DE : W := (limbs 0x3fe00fffffffff00 0x100804020100804)
def DF : W := (limbs 0x3fe00fffffffff00 0x904824120904824)
def DG : W := (limbs 0x3fe00fffffffff00 0x4924924924924924)
def DH : W := (limbs 0x3fe00fffffffff00 0x4b65b2d96cb65b2d)
def DJ : W := (limbs 0x3fe00fffffffff00 0x71389c4e271389c4)
def DK : W := (limbs 0x3fe00fffffffff00 0x793c9e4f2793c9e4)
def DL : W := (limbs 0x3fe00fffffffffff 0x8100804020100804)
def DM : W := (limbs 0x3fe00fffffffffff 0x83c1e0f0783c1e0f)
def DN : W := (limbs 0x3fe00fffffffffff 0xc924924924924924)
def DO : W := (limbs 0x3fe00fffffffffff 0xcbe5f2f97cbe5f2f)
def DP : W := (limbs 0x3fe00fffffffffff 0xfd3e9f4fa7d3e9f4)
def DQ : W := (limbs 0x3ffff00000000000 0x0)
def DR : W := (limbs 0x3ffff00000000000 0xe070381c0e07038)
def DS : W := (limbs 0x3ffff00000000000 0x70381c0e070381c0)
def DU : W := (limbs 0x3ffff00000000000 0x7e3f1f8fc7e3f1f8)
def DV : W := (limbs 0x3ffff000000000ff 0x8e070381c0e07038)
def DW : W := (limbs 0x3ffff000000000ff 0xf0381c0e070381c0)
def DX : W := (limbs 0x3ffff0000001ff00 0x0)
def DY : W := (limbs 0x3ffff0000001ff00 0xe070381c0e07038)
def DZ : W := (limbs 0x3ffff0000001ff00 0x4924924924924924)
def Ea : W := (limbs 0x3ffff0000001ff00 0x4f2793c9e4f2793c)
def Eb : W := (limbs 0x3ffff0000001ff00 0x70381c0e070381c0)
def Ec : W := (limbs 0x3ffff0000001ff00 0x793c9e4f2793c9e4)
def Ed : W := (limbs 0x3ffff0000001ff00 0x7f3f9fcfe7f3f9fc)
def Ef : W := (limbs 0x3ffff0000001ffff 0x80c06030180c0603)
def Eg : W := (limbs 0x3ffff00003fe0000 0x0)
def Eh : W := (limbs 0x3ffff00003fe0000 0x241209048241209)
def Ei : W := (limbs 0x3ffff00003fe0000 0x6432190c8643219)
def Ej : W := (limbs 0x3ffff00003fe0000 0xa45229148a45229)
def Ek : W := (limbs 0x3ffff00003fe0000 0xe070381c0e07038)
def El : W := (limbs 0x3ffff00003fe0000 0xe472391c8e47239)
def Em : W := (limbs 0x3ffff00003fe0000 0x7e7f3f9fcfe7f3f9)
def En : W := (limbs 0x3ffff00003fe00ff 0x8241209048241209)
def Eo : W := (limbs 0x3ffff00003fe00ff 0x8e472391c8e47239)
def Er : W := (limbs 0x3ffff00003ffff00 0x0)
def Es : W := (limbs 0x3ffff00003ffff00 0x241209048241209)
def Et : W := (limbs 0x3ffff00003ffff00 0xe472391c8e47239)
def Eu : W := (limbs 0x3ffff00003ffff00 0x4f2793c9e4f2793c)
def Ev : W := (limbs 0x3ffff00003ffff00 0x4f67b3d9ecf67b3d)
def Ew : W := (limbs 0x3ffff00003ffffff 0x82c160b0582c160b)
def Ex : W := (limbs 0x3ffff00003ffffff 0x8e472391c8e47239)
def Ey : W := (limbs 0x3ffff00003ffffff 0x8ec763b1d8ec763b)
def Ez : W := (limbs 0x3ffff007fc000000 0x0)
def EA : W := (limbs 0x3ffff007fc000000 0x1088442211088442)
def EC : W := (limbs 0x3ffff007fc000000 0x30984c26130984c2)
def ED : W := (limbs 0x3ffff007fc000000 0x50a8542a150a8542)
def EE : W := (limbs 0x3ffff007fc000000 0x70381c0e070381c0)
def EF : W := (limbs 0x3ffff007fc000000 0x70b85c2e170b85c2)
def EG : W := (limbs 0x3ffff007fc000000 0x7ebf5fafd7ebf5fa)
def EH : W := (limbs 0x3ffff007fc0000ff 0x9088442211088442)
def EI : W := (limbs 0x3ffff007fc0000ff 0xf0b85c2e170b85c2)
def EJ : W := (limbs 0x3ffff007fc01ff00 0x0)
def EK : W := (limbs 0x3ffff007fc01ff00 0x1088442211088442)
def EL : W := (limbs 0x3ffff007fc01ff00 0x70b85c2e170b85c2)
def EN : W := (limbs 0x3ffff007fc01ff00 0x793c9e4f2793c9e4)
def EO : W := (limbs 0x3ffff007fc01ff00 0x79bcde6f379bcde6)
def EP : W := (limbs 0x3ffff007fc01ffff 0x90c86432190c8643)
def EQ : W := (limbs 0x3ffff007fc01ffff 0xf0b85c2e170b85c2)
def ER : W := (limbs 0x3ffff007fc01ffff 0xf0f87c3e1f0f87c3)
def ES : W := (limbs 0x3ffff007fffe0000 0x0)
def ET : W := (limbs 0x3ffff007fffe0000 0x241209048241209)
def EU : W := (limbs 0x3ffff007fffe0000 0xe472391c8e47239)
def EV : W := (limbs 0x3ffff007fffe0000 0x1088442211088442)
def EW : W := (limbs 0x3ffff007fffe0000 0x12c964b2592c964b)
def EY : W := (limbs 0x3ffff007fffe0000 0x1ecf67b3d9ecf67b)
def EZ : W := (limbs 0x3ffff007fffe0000 0x70b85c2e170b85c2)
def Fa : W := (limbs 0x3ffff007fffe0000 0x72f97cbe5f2f97cb)
def Fb : W := (limbs 0x3ffff007fffe0000 0x7eff7fbfdfeff7fb)
def Fc : W := (limbs 0x3ffff007ffffffff 0x82c160b0582c160b)
def Fd : W := (limbs 0x3ffff007ffffffff 0x90c86432190c8643)
def Fe : W := (limbs 0x3ffff007ffffffff 0x92c964b2592c964b)
def Ff : W := (limbs 0x3ffffff8000000ff 0xa412090482412090)
def Fg : W := (limbs 0x3ffffff8000000ff 0xae170b85c2e170b8)
def Fh : W := (limbs 0x3ffffff8000000ff 0xf43a1d0e8743a1d0)
def Fj : W := (limbs 0x3ffffff8000000ff 0xfe3f1f8fc7e3f1f8)
def Fk : W := (limbs 0x3ffffff80001ffff 0xa412090482412090)
def Fl : W := (limbs 0x3ffffff80001ffff 0xae170b85c2e170b8)
def Fm : W := (limbs 0x3ffffff80001ffff 0xef379bcde6f379bc)
def Fn : W := (limbs 0x3ffffff80001ffff 0xf43a1d0e8743a1d0)
def Fo : W := (limbs 0x3ffffff80001ffff 0xfd3e9f4fa7d3e9f4)
def Fp : W := (limbs 0x3ffffff80001ffff 0xff3f9fcfe7f3f9fc)
def Fq : W := (limbs 0x3ffffff803fe0000 0xe472391c8e47239)
def Fr : W := (limbs 0x3ffffff803fe00ff 0xae170b85c2e170b8)
def Fs : W := (limbs 0x3ffffff803fe00ff 0xae572b95cae572b9)
def Fu : W := (limbs 0x3ffffffffc000000 0x70b85c2e170b85c2)
def Fv : W := (limbs 0x3ffffffffc0000ff 0xf43a1d0e8743a1d0)
def Fw : W := (limbs 0x3ffffffffc0000ff 0xf4ba5d2e974ba5d2)
def Fx : W := (limbs 0x3ffffffffffe0000 0x100804020100804)
def Fy : W := (limbs 0x3ffffffffffe0000 0xf0783c1e0f0783c)
def Fz : W := (limbs 0x3ffffffffffe0000 0xf47a3d1e8f47a3d)
def FA : W := (limbs 0x3ffffffffffe0000 0x71389c4e271389c4)
def FB : W := (limbs 0x3ffffffffffe0000 0x71b8dc6e371b8dc6)
def FC : W := (limbs 0x3fffffffffffff00 0x100804020100804)
def FD : W := (limbs 0x3fffffffffffff00 0xf0783c1e0f0783c)
def FF : W := (limbs 0x3fffffffffffff00 0x4924924924924924)
def FG : W := (limbs 0x3fffffffffffff00 0x4f2793c9e4f2793c)
def FH : W := (limbs 0x3fffffffffffff00 0x4f67b3d9ecf67b3d)
def FI : W := (limbs 0x3fffffffffffff00 0x71389c4e271389c4)
def FJ : W := (limbs 0x3fffffffffffff00 0x793c9e4f2793c9e4)
def FK : W := (limbs 0x3fffffffffffff00 0x79bcde6f379bcde6)
def t2 := (n (n (n (n z [FM,Fe,FC] z) [FM,Fe,FF] z) [Gg,Fe,Fk] (n (n z [Gp,Fe,Ff] z) [AL,DE,Fe] z)) [AL,DG,Fe] (n (n (n z [AR,Dy,Fe] z) [Bm,Dd,Fe] z) [Bt,CV,Fe] (n z [Bw,CV,Fe] z)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht2 : t2.all (blocked 1 z) = true := by
  decide +kernel
theorem s2 : sound 2 t2 := layer_sound (empty_sound 1) ht2
def t3aa := (n (n (n (n (n z [BB,FM,Fe,Fx] z) [BB,Gg,Fc,Fv] (n z [BB,Gg,Fd,Fr] z)) [BB,Gg,Fe,Ff] (n (n z [BB,AA,Dy,Fr] z) [BB,AL,Dy,Fe] (n z [BB,AO,Dy,Fd] z))) [BB,Bm,CI,Fv] (n (n (n z [BB,Bm,CV,Fe] z) [BB,Bm,CZ,Fc] (n z [CF,Gg,Eh,Fw] z)) [CF,Gg,El,Fu] (n (n z [CF,Gg,EA,Fs] z) [CF,Gg,EF,Fq] (n z [CF,Ai,Dy,Fs] z)))) [CF,Bm,Cp,Fw] (n (n (n (n z [CQ,FM,Gp,ES] z) [CQ,FM,EW,FF] (n z [CQ,Gp,EW,Ff] z)) [CQ,AL,DG,EW] (n (n z [CQ,Bw,CV,EW] z) [FM,Gg,AA,Er] (n z [FM,Gg,CI,EJ] z))) [FM,Gg,DX,Fe] (n (n (n z [FM,Gg,DZ,Fe] z) [FM,Gg,Eu,Fd] (n z [FM,Gg,Ex,EQ] z)) [FM,Gg,EN,Fc] (n (n z [FM,Gp,AA,Eg] z) [FM,Gp,CI,Ez] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3aa : t3aa.all (blocked 2 t2) = true := by
  decide +kernel
def t3ab := (n (n (n (n (n z [FM,Gp,Ek,Fd] z) [FM,Gp,EE,Fc] (n z [FM,Gq,El,EQ] z)) [FM,Gq,Ex,EF] (n (n z [FM,Gv,DE,Fe] z) [FM,Gv,DG,Fe] (n z [FM,GA,DG,Fd] z))) [FM,GI,Dy,Fe] (n (n (n z [FM,GP,Dy,Fe] z) [FM,GU,Dy,Fd] (n z [FM,Ag,CI,DE] z)) [FM,Ag,CI,DG] (n (n z [FM,Ai,CI,FC] z) [FM,Ai,CI,FF] (n z [FM,AA,Bt,Co] z)))) [FM,AA,Bw,Co] (n (n (n (n z [FM,AA,Cp,FC] z) [FM,AA,Cp,FF] (n z [FM,Bm,BR,Fe] z)) [FM,Bm,BW,Fe] (n (n z [FM,Bm,Cd,Fc] z) [FM,Bt,BF,Fe] (n z [FM,Bw,BF,Fe] z))) [FM,Bw,BJ,Fc] (n (n (n z [FU,Gg,El,EF] z) [FW,Gq,El,EF] (n z [FX,Gq,El,EF] z)) [Gg,Gv,Dd,Fe] (n (n z [Gg,GI,CV,Fe] z) [Gg,GP,CV,Fe] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3ab : t3ab.all (blocked 2 t2) = true := by
  decide +kernel
def t3a := (n t3aa [FM,Gp,DQ,Fe] t3ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3a : t3a.all (blocked 2 t2) = true := by
  simp only [t3a, ReplayTree.all, n, ht3aa, ht3ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t3ba := (n (n (n (n (n z [Gg,GW,Cp,Fw] z) [Gg,Ag,CI,Dd] (n z [Gg,Ag,CI,Dh] z)) [Gg,Ai,AO,CE] (n (n z [Gg,Ai,Cf,Fs] z) [Gg,Ai,CI,Fk] (n z [Gg,Ap,CI,CZ] z))) [Gg,As,CZ,Fc] (n (n (n z [Gg,Aw,Cp,CZ] z) [Gg,AA,AO,Cx] (n z [Gg,AA,AR,Co] z)) [Gg,AA,AT,Co] (n (n z [Gg,AA,Cp,Fk] z) [Gg,AL,BR,Fe] (n z [Gg,AL,BW,Fe] z)))) [Gg,AO,Cz,Fd] (n (n (n (n z [Gg,AR,BF,Fe] z) [Gg,Bc,Cd,Fc] (n z [Gm,Ag,CI,CZ] z)) [Gm,AA,AO,Co] (n (n z [Gp,Gv,CV,Fe] z) [Gp,GA,Dn,Fd] (n z [Gp,Ag,CI,CV] z))) [Gp,Ai,CI,Ff] (n (n (n z [Gp,AA,AL,Co] z) [Gp,AA,Cp,Ff] (n z [Gp,AL,BF,Fe] z)) [Gp,Bc,BJ,Fc] (n (n z [GA,Ai,Dt,DL] z) [GA,Ai,Dt,DN] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3ba : t3ba.all (blocked 2 t2) = true := by
  decide +kernel
def t3bb := (n (n (n (n (n z [GA,AA,Dn,DG] z) [GU,AA,Dn,Dy] (n z [Ai,AL,CI,DE] z)) [Ai,AL,CI,DG] (n (n z [Ai,AO,CI,DL] z) [Ai,Bm,CI,Dd] (n z [Ai,Bm,CI,Dh] z))) [Ai,Bt,CI,CZ] (n (n (n z [Ai,Bw,CI,CV] z) [AA,AL,Cp,DG] (n z [AA,AO,Cp,DE] z)) [AA,AO,CI,DE] (n (n z [AA,AO,Do,DG] z) [AA,AR,Cp,Dy] z))) [AA,AT,Cp,Dy] (n (n (n (n z [AA,AZ,Do,Dy] z) [AA,AZ,Dy,Fs] (n z [AA,Bt,Cp,CV] z)) [AA,Bt,CI,CZ] (n (n z [AA,Bw,Cp,CV] z) [AA,Bz,Cp,CZ] (n z [Bc,Bm,Cd,CI] z))) [Bc,Bw,BJ,CI] (n (n (n z [Be,Bm,CI,Dk] z) [Be,Bw,CI,CZ] (n z [Bk,Bz,BJ,Cp] z)) [Bk,BC,BJ,Cp] (n (n z [Bl,Bz,BJ,Cp] z) [Bm,CI,Dk,Fw] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3bb : t3bb.all (blocked 2 t2) = true := by
  decide +kernel
def t3b := (n t3ba [GA,Ai,Dv,DL] t3bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3b : t3b.all (blocked 2 t2) = true := by
  simp only [t3b, ReplayTree.all, n, ht3ba, ht3bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t3 := (n t3a [Gg,GU,Dn,Fd] t3b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht3 : t3.all (blocked 2 t2) = true := by
  simp only [t3, ReplayTree.all, n, ht3a, ht3b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s3 : sound 3 t3 := layer_sound s2 ht3
def t4aaaaa := (n (n (n (n (n z [AJ,FL,Gg,El,EF] z) [AJ,FM,Gj,El,EF] (n z [AJ,Gg,Ag,CI,CZ] z)) [AJ,Gg,AA,AO,Co] (n (n z [AJ,Ai,Bm,CI,CZ] z) [AJ,AA,AO,Cp,Dy] (n z [BB,CQ,FM,Gg,ES] z))) [BB,CQ,FM,EW,Fx] (n (n (n z [BB,CQ,FM,EY,Fx] z) [BB,CQ,FM,Fa,Fx] (n z [BB,CQ,FM,Fb,Fx] z)) [BB,CQ,Gg,ET,Fv] (n (n z [BB,CQ,Gg,EV,Fr] z) [BB,CQ,Gg,EW,Ff] z))) [BB,CQ,Ai,Dy,Fr] (n (n (n (n z [BB,CQ,AL,Dy,EW] z) [BB,CQ,AO,Dy,EV] (n z [BB,CQ,Bm,Cp,Fv] z)) [BB,CQ,Bm,CV,EW] (n (n z [BB,CQ,Bm,CZ,ET] z) [BB,FM,Gg,AA,Eg] z)) [BB,FM,Gg,CI,Ez] (n (n (n z [BB,FM,Gg,DQ,Fe] z) [BB,FM,Gg,Ek,Fd] (n z [BB,FM,Gg,EE,Fc] z)) [BB,FM,Gv,Dy,Fe] (n (n z [BB,FM,GA,Dy,Fd] z) [BB,FM,Ag,CI,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaaa : t4aaaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaaab := (n (n (n (n (n z [BB,FM,AA,Bm,Co] z) [BB,FM,AA,Cp,Fx] (n z [BB,FM,AA,Dy,Ek] z)) [BB,FM,AA,El,Fx] (n (n z [BB,FM,Bm,BF,Fe] z) [BB,FM,Bm,BJ,Fc] z)) [BB,FM,Bm,CI,EE] (n (n (n z [BB,FM,CI,EF,Fx] z) [BB,FX,Gj,El,EF] (n z [BB,Gg,Gv,CI,Dw] z)) [BB,Gg,Gv,CS,CZ] (n (n z [BB,Gg,Gv,CV,Fe] z) [BB,Gg,GA,Dn,Fd] z))) [BB,Gg,Ag,CI,CV] (n (n (n (n z [BB,Gg,Ag,CI,CZ] z) [BB,Gg,Ag,CI,Fv] (n z [BB,Gg,Ag,CZ,Fc] z)) [BB,Gg,Ai,CG,Fr] (n (n z [BB,Gg,Ai,CI,Ff] z) [BB,Gg,Ai,Ew,Fh] z)) [BB,Gg,Ax,Cp,Fv] (n (n (n z [BB,Gg,AA,AL,Co] z) [BB,Gg,AA,AO,Co] (n z [BB,Gg,AA,Ba,BF] z)) [BB,Gg,AA,Co,Fr] (n (n z [BB,Gg,AA,Cp,Ff] z) [BB,Gg,AG,AO,BF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaab : t4aaaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaaa := (n t4aaaaa [BB,FM,Ai,CI,Fx] t4aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaa : t4aaaa.all (blocked 3 t3) = true := by
  simp only [t4aaaa, ReplayTree.all, n, ht4aaaaa, ht4aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aaaba := (n (n (n (n (n z [BB,Gg,AO,Co,Fd] z) [BB,Gg,Bc,BJ,Fc] (n z [BB,Gg,Cp,EP,Fg] z)) [BB,GA,Ai,Dt,DC] (n (n z [BB,GA,AA,Dn,Dy] z) [BB,Ag,Bm,CI,CZ] (n z [BB,Ai,AL,CI,Dy] z))) [BB,Ai,AO,CG,Dy] (n (n (n z [BB,Ai,AO,CI,DC] z) [BB,Ai,Bm,CI,CV] (n z [BB,Ai,Bm,CI,CZ] z)) [BB,Ai,Bm,CI,Fh] (n (n z [BB,Ai,Bm,CZ,Ew] z) [BB,Ai,Bn,CI,CZ] z))) [BB,Ak,Bm,CI,CZ] (n (n (n (n z [BB,Ax,Bm,Cp,CZ] z) [BB,AA,AL,Cp,Dy] (n z [BB,AA,AO,Co,Dy] z)) [BB,AA,AO,Cp,Dy] (n (n z [BB,AA,AO,Cp,DA] z) [BB,AA,AO,Cv,Dy] z)) [BB,AA,AO,CI,Dy] (n (n (n z [BB,AA,AO,Do,Dy] z) [BB,AA,AO,Dy,El] (n z [BB,AA,AO,Dy,EW] z)) [BB,AA,AO,Dy,Fe] (n (n z [BB,AA,AO,Dy,Fs] z) [BB,AA,Bm,Cp,CV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaaba : t4aaaba.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaabb := (n (n (n (n (n z [BB,AA,Br,Cp,CZ] z) [BB,AA,Cp,Dy,Fg] (n z [BB,AO,Cp,Dy,EP] z)) [BB,Bc,Bm,BJ,CI] (n (n z [BB,Be,Bm,CI,CZ] z) [BB,Bk,Br,BJ,Cp] z)) [BB,Bm,CI,CZ,EF] (n (n (n z [BB,Bm,CI,CZ,EW] z) [BB,Bm,CI,CZ,Fe] (n z [BB,Bm,CI,CZ,Fw] z)) [CF,FE,Gg,El,EF] (n (n z [CF,FM,Gg,Eh,EF] z) [CF,FM,Gg,El,EA] z))) [CF,FM,Gg,El,EF] (n (n (n (n z [CF,FM,Gg,El,EQ] z) [CF,FM,Gg,Ex,EF] (n z [CF,FM,Gq,El,EF] z)) [CF,FM,Ai,Dy,El] (n (n z [CF,FM,Bm,Cp,EF] z) [CF,FW,Gg,El,EF] z)) [CF,FX,Gg,El,EF] (n (n (n z [CF,Gg,Gv,Cp,Fw] z) [CF,Gg,GA,Cp,Fu] (n z [CF,Gg,GA,Dl,EF] z)) [CF,Gg,GA,Do,EA] (n (n z [CF,Gg,Ag,Cp,CZ] z) [CF,Gg,Ai,AO,Co] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaabb : t4aaabb.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaab := (n t4aaaba [BB,AA,Bm,CI,CZ] t4aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaab : t4aaab.all (blocked 3 t3) = true := by
  simp only [t4aaab, ReplayTree.all, n, ht4aaaba, ht4aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aaa := (n t4aaaa [BB,Gg,AL,BF,Fe] t4aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaa : t4aaa.all (blocked 3 t3) = true := by
  simp only [t4aaa, ReplayTree.all, n, ht4aaaa, ht4aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aabaa := (n (n (n (n (n z [CF,Gg,Ai,BJ,Fq] z) [CF,Gg,Ai,CT,El] (n z [CF,Gg,Ai,CZ,Eh] z)) [CF,Gg,AH,Cp,EF] (n (n z [CF,Gg,AO,Cp,EA] z) [CF,Gg,AO,El,EF] (n z [CF,Gg,Bb,BJ,El] z))) [CF,Gg,Be,BJ,Eh] (n (n (n z [CF,Gg,Be,El,EF] z) [CF,Gg,CZ,El,EF] (n z [CF,Gg,Do,El,EF] z)) [CF,Gg,El,EF,Fs] (n (n z [CF,Gg,El,EF,Fw] z) [CF,GA,Ai,Do,Dy] z))) [CF,Ai,AO,Cp,Dy] (n (n (n (n z [CF,Ai,Bm,Cp,CZ] z) [CF,Be,Bm,BJ,Cp] (n z [CQ,FM,Gg,DZ,EW] z)) [CQ,FM,Gg,Et,EL] (n (n z [CQ,FM,Gg,Eu,EV] z) [CQ,FM,Gg,EN,ET] z)) [CQ,FM,Gm,Eh,EF] (n (n (n z [CQ,FM,Gm,El,EA] z) [CQ,FM,Gm,El,EF] (n z [CQ,FM,Gm,El,EL] z)) [CQ,FM,Gm,Et,EF] (n (n z [CQ,FM,Gp,Ag,Co] z) [CQ,FM,Gp,Ai,Eg] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabaa : t4aabaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4aabab := (n (n (n (n (n z [CQ,FM,Gp,DQ,EW] z) [CQ,FM,Gp,Eh,EA] (n z [CQ,FM,Gp,Ek,EV] z)) [CQ,FM,Gp,El,EV] (n (n z [CQ,FM,Gp,EE,ET] z) [CQ,FM,Gp,EF,ET] z)) [CQ,FM,Gq,El,EF] (n (n (n z [CQ,FM,Gv,DG,EW] z) [CQ,FM,GA,DG,EV] (n z [CQ,FM,GP,Dy,EW] z)) [CQ,FM,GU,Dy,EV] (n (n z [CQ,FM,GU,Dz,EV] z) [CQ,FM,Ag,Cp,DG] z))) [CQ,FM,Ai,Bw,Co] (n (n (n (n z [CQ,FM,Ai,Cp,FF] z) [CQ,FM,Ai,DE,El] (n z [CQ,FM,Ai,DG,Eh] z)) [CQ,FM,Bm,BW,EW] (n (n z [CQ,FM,Bm,Cd,ET] z) [CQ,FM,Bp,Cd,ET] z)) [CQ,FM,Bt,Cp,EF] (n (n (n z [CQ,FM,Bw,BF,EW] z) [CQ,FM,Bw,BJ,ET] (n z [CQ,FM,Bw,Cp,EA] z)) [CQ,FW,Gg,Eh,EF] (n (n z [CQ,FW,Gg,El,EA] z) [CQ,FW,Gg,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabab : t4aabab.all (blocked 3 t3) = true := by
  decide +kernel
def t4aaba := (n t4aabaa [CQ,FM,Gp,Cp,Ez] t4aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aaba : t4aaba.all (blocked 3 t3) = true := by
  simp only [t4aaba, ReplayTree.all, n, ht4aabaa, ht4aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aabba := (n (n (n (n (n z [CQ,FW,Gg,Et,EF] z) [CQ,FW,Gm,El,EF] (n z [CQ,FW,Ai,Dy,El] z)) [CQ,FW,Bm,Cp,EF] (n (n z [CQ,FY,Gg,El,EF] z) [CQ,FZ,Gg,El,EF] (n z [CQ,Gb,Gg,Eh,Fw] z))) [CQ,Gb,Gg,El,Fu] (n (n (n z [CQ,Gb,Gg,EA,Fs] z) [CQ,Gb,Gg,EF,Fq] (n z [CQ,Gb,Ai,Dy,Fs] z)) [CQ,Gb,Bm,Cp,Fw] (n (n z [CQ,Gg,GP,CV,EW] z) [CQ,Gg,GU,Dn,EV] z))) [CQ,Gg,Ag,Cp,Dh] (n (n (n (n z [CQ,Gg,Ai,AO,Cx] z) [CQ,Gg,Ai,AT,Co] (n z [CQ,Gg,Ai,Dh,Eh] z)) [CQ,Gg,Ap,Cp,CZ] (n (n z [CQ,Gg,As,CZ,ET] z) [CQ,Gg,AL,BW,EW] z)) [CQ,Gg,AO,Cz,EV] (n (n (n z [CQ,Gg,AT,Cp,EA] z) [CQ,Gg,AT,El,EF] (n z [CQ,Gg,AT,Et,EF] z)) [CQ,Gg,AZ,Do,EA] (n (n z [CQ,Gg,AZ,EA,Fs] z) [CQ,Gg,Bc,Cd,ET] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabba : t4aabba.all (blocked 3 t3) = true := by
  decide +kernel
def t4aabbb := (n (n (n (n (n z [CQ,Gg,Dh,El,EF] z) [CQ,Gg,Dh,El,EL] (n z [CQ,Gg,Dk,Eh,Fw] z)) [CQ,Gm,Ag,Cp,CZ] (n (n z [CQ,Gm,Ai,AO,Co] z) [CQ,Gm,Ai,CZ,Eh] z)) [CQ,Gm,AO,Cp,EA] (n (n (n z [CQ,Gm,AO,El,EF] z) [CQ,Gm,CZ,El,EF] (n z [CQ,Gp,Gv,CV,EW] z)) [CQ,Gp,GA,Dn,EV] (n (n z [CQ,Gp,Ag,Cp,CV] z) [CQ,Gp,Ai,AL,Co] z))) [CQ,Gp,Ai,Cp,Ff] (n (n (n (n z [CQ,Gp,Ai,CV,Eh] z) [CQ,Gp,AL,BF,EW] (n z [CQ,Gp,AL,Cp,EA] z)) [CQ,Gp,AO,Do,EA] (n (n z [CQ,Gp,Bc,BJ,ET] z) [CQ,Gp,Be,CZ,Eh] z)) [CQ,GA,Ai,Dn,DG] (n (n (n z [CQ,GU,Ai,Dn,Dy] z) [CQ,GU,Ai,Dn,Dz] (n z [CQ,GU,Ai,Dp,Dz] z)) [CQ,GU,AE,CZ,Dz] (n (n z [CQ,Ai,AL,Cp,DG] z) [CQ,Ai,AO,Cp,DE] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabbb : t4aabbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4aabb := (n t4aabba [CQ,Gg,Be,Dk,Eh] t4aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aabb : t4aabb.all (blocked 3 t3) = true := by
  simp only [t4aabb, ReplayTree.all, n, ht4aabba, ht4aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aab := (n t4aaba [CQ,FW,Gg,El,EL] t4aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aab : t4aab.all (blocked 3 t3) = true := by
  simp only [t4aab, ReplayTree.all, n, ht4aaba, ht4aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aa := (n t4aaa [CF,Gg,Ai,BF,Fs] t4aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aa : t4aa.all (blocked 3 t3) = true := by
  simp only [t4aa, ReplayTree.all, n, ht4aaa, ht4aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abaaa := (n (n (n (n (n z [CQ,Ai,AO,Do,DG] z) [CQ,Ai,AT,Cp,Dy] (n z [CQ,Ai,AZ,Do,Dy] z)) [CQ,Ai,AZ,Dy,Fs] (n (n z [CQ,Ai,Bm,Cp,Dh] z) [CQ,Ai,Bt,Cp,CZ] (n z [CQ,Ai,Bw,Cp,CV] z))) [CQ,AA,Bt,Cp,CZ] (n (n (n z [CQ,AO,Bp,Cd,CP] z) [CQ,Bc,Bm,Cd,Cp] (n z [CQ,Bc,Bp,Cd,Cp] z)) [CQ,Bc,Bw,BJ,Cp] (n (n z [CQ,Bd,Bp,Cd,Cp] z) [CQ,Be,Bm,Cp,Dk] z))) [CQ,Be,Bw,Cp,CZ] (n (n (n (n z [CQ,Bm,Cp,Dk,Fw] z) [Dx,FX,Gg,El,EF] (n z [DI,FW,Gg,El,EF] z)) [FM,Gg,Gv,BR,Fe] (n (n z [FM,Gg,Gv,BW,Fe] z) [FM,Gg,Gv,Cd,CS] z)) [FM,Gg,GA,Ai,CE] (n (n (n z [FM,Gg,GA,AA,Cx] z) [FM,Gg,GA,Cz,Fd] (n z [FM,Gg,GA,CH,EQ] z)) [FM,Gg,GI,AA,Co] (n (n z [FM,Gg,GI,BF,Fe] z) [FM,Gg,GM,AA,Co] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abaaa : t4abaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4abaab := (n (n (n (n (n z [FM,Gg,GP,BF,Fe] z) [FM,Gg,GU,AA,Co] (n z [FM,Gg,GU,AG,BF] z)) [FM,Gg,GU,Co,Fd] (n (n z [FM,Gg,GW,Cp,EF] z) [FM,Gg,GY,Cp,EQ] z)) [FM,Gg,Ag,BR,CI] (n (n (n z [FM,Gg,Ag,BW,CI] z) [FM,Gg,Ag,Ca,CI] (n z [FM,Gg,Ag,Cd,CI] z)) [FM,Gg,Ag,Cd,Fc] (n (n z [FM,Gg,Ag,CI,Dk] z) [FM,Gg,Ag,CI,DK] z))) [FM,Gg,Ag,CI,EN] (n (n (n (n z [FM,Gg,Ai,Cf,El] z) [FM,Gg,Ai,Ck,Ex] (n z [FM,Gg,Ai,CG,Eu] z)) [FM,Gg,Ai,CI,DX] (n (n z [FM,Gg,Ai,CI,DZ] z) [FM,Gg,Ai,Ec,Ew] z)) [FM,Gg,Ap,BJ,CI] (n (n (n z [FM,Gg,As,BJ,Fc] z) [FM,Gg,Aw,BJ,Cp] (n z [FM,Gg,Ax,Cp,EN] z)) [FM,Gg,Az,BJ,Ex] (n (n z [FM,Gg,AA,AZ,Co] z) [FM,Gg,AA,Bx,Co] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abaab : t4abaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4abaa := (n t4abaaa [FM,Gg,GP,AA,Co] t4abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abaa : t4abaa.all (blocked 3 t3) = true := by
  simp only [t4abaa, ReplayTree.all, n, ht4abaaa, ht4abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4ababa := (n (n (n (n (n z [FM,Gg,AA,Cp,DX] z) [FM,Gg,AA,Cp,DZ] (n z [FM,Gg,AA,Eb,Es] z)) [FM,Gg,Cp,Ea,EP] (n (n z [FM,Gg,CI,DY,EK] z) [FM,Gm,GA,AA,Co] (n z [FM,Gm,Ag,BJ,CI] z))) [FM,Gm,AA,El,EF] (n (n (n z [FM,Gm,CI,El,EF] z) [FM,Gp,Gv,AA,Co] (n z [FM,Gp,Gv,BF,Fe] z)) [FM,Gp,Gv,BJ,CS] (n (n z [FM,Gp,GA,Ai,CE] z) [FM,Gp,GA,AA,Co] z))) [FM,Gp,GA,AA,Cx] (n (n (n (n z [FM,Gp,GA,AG,BF] z) [FM,Gp,GA,Co,Fd] (n z [FM,Gp,GU,AA,Co] z)) [FM,Gp,Ag,BF,CI] (n (n z [FM,Gp,Ag,BJ,CI] z) [FM,Gp,Ag,BJ,Fc] z)) [FM,Gp,Ag,Cd,CI] (n (n (n z [FM,Gp,Ag,CI,CZ] z) [FM,Gp,Ag,CI,DB] (n z [FM,Gp,Ag,CI,DK] z)) [FM,Gp,Ag,CI,EE] (n (n z [FM,Gp,Ai,CG,Ek] z) [FM,Gp,Ai,CI,DQ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ababa : t4ababa.all (blocked 3 t3) = true := by
  decide +kernel
def t4ababb := (n (n (n (n (n z [FM,Gp,Ap,BJ,CI] z) [FM,Gp,Aw,BJ,Cp] (n z [FM,Gp,Ax,Cp,EE] z)) [FM,Gp,AA,AO,Co] (n (n z [FM,Gp,AA,Bo,Co] z) [FM,Gp,AA,Bx,Co] z)) [FM,Gp,AA,Co,Ek] (n (n (n z [FM,Gp,AA,Cp,DQ] z) [FM,Gp,AA,DB,Ek] (n z [FM,Gp,AA,DS,Eh] z)) [FM,Gp,AA,Eh,EF] (n (n z [FM,Gp,AA,El,FB] z) [FM,Gp,Bo,CI,EE] z))) [FM,Gp,Cp,DR,EP] (n (n (n (n z [FM,Gp,CI,DR,EA] z) [FM,Gp,CI,El,EA] (n z [FM,Gp,CI,EF,Fz] z)) [FM,Gp,El,EF,Fe] (n (n z [FM,Gq,GA,Cp,EQ] z) [FM,Gq,GA,CH,EF] z)) [FM,Gq,GY,Cp,EF] (n (n (n z [FM,Gq,Ai,BJ,Ex] z) [FM,Gq,Ai,Ck,El] (n z [FM,Gq,Az,BJ,El] z)) [FM,Gv,Ai,CI,DE] (n (n z [FM,Gv,Ai,CI,DG] z) [FM,Gv,AA,Cp,DG] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ababb : t4ababb.all (blocked 3 t3) = true := by
  decide +kernel
def t4abab := (n t4ababa [FM,Gp,Ai,DS,Ew] t4ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abab : t4abab.all (blocked 3 t3) = true := by
  simp only [t4abab, ReplayTree.all, n, ht4ababa, ht4ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4aba := (n t4abaa [FM,Gg,AA,Co,Eu] t4abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4aba : t4aba.all (blocked 3 t3) = true := by
  simp only [t4aba, ReplayTree.all, n, ht4abaa, ht4abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abbaa := (n (n (n (n (n z [FM,GA,Ai,CI,DE] z) [FM,GA,Ai,CI,DF] (n z [FM,GA,Ai,CI,DG] z)) [FM,GA,Ai,CI,DL] (n (n z [FM,GA,Ai,CI,DN] z) [FM,GA,Ai,DE,Fe] (n z [FM,GA,Ai,DG,Fe] z))) [FM,GA,AA,Co,DG] (n (n (n z [FM,GA,AA,Cp,DE] z) [FM,GA,AA,Cp,DG] (n z [FM,GA,AA,CI,DE] z)) [FM,GA,AA,CI,DG] (n (n z [FM,GA,AA,Do,DG] z) [FM,GA,AA,DG,EW] z))) [FM,GA,AA,DG,Fe] (n (n (n (n z [FM,GA,Cp,DG,EP] z) [FM,GA,CI,DE,EF] (n z [FM,GA,CI,DE,EK] z)) [FM,GA,CI,DG,EA] (n (n z [FM,GI,AA,Cp,Dy] z) [FM,GM,AA,Cp,Dy] z)) [FM,GP,Ai,CI,Dy] (n (n (n z [FM,GP,AA,Cp,Dy] z) [FM,GU,Ai,CG,Dy] (n z [FM,GU,Ai,CI,DE] z)) [FM,GU,Ai,CI,DG] (n (n z [FM,GU,AA,Co,Dy] z) [FM,GU,AA,Cp,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbaa : t4abbaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4abbab := (n (n (n (n (n z [FM,GU,AA,Cp,DG] z) [FM,GU,AA,Cv,Dy] (n z [FM,GU,AA,CI,Dy] z)) [FM,GU,AA,Do,Dy] (n (n z [FM,GU,AA,Dy,El] z) [FM,GU,AA,Dy,EW] z)) [FM,GU,AA,Dy,Fe] (n (n (n z [FM,GU,Cp,Dy,EP] z) [FM,Ag,Bm,Cd,CI] (n z [FM,Ag,Bo,CI,DK] z)) [FM,Ag,Bw,BJ,CI] (n (n z [FM,Ag,Bx,CI,DK] z) [FM,Ai,AO,CI,DE] z))) [FM,Ai,AO,CI,DG] (n (n (n (n z [FM,Ai,Bm,BR,CI] z) [FM,Ai,Bm,BW,CI] (n z [FM,Ai,Bm,Ca,CI] z)) [FM,Ai,Bm,Cd,CI] (n (n z [FM,Ai,Bm,Cd,Ew] z) [FM,Ai,Bm,CI,Dk] z)) [FM,Ai,Bm,CI,DK] (n (n (n z [FM,Ai,Bm,CI,Ec] z) [FM,Ai,Bm,CI,FJ] (n z [FM,Ai,Bn,Cd,CI] z)) [FM,Ai,Bo,CG,DK] (n (n z [FM,Ai,Bo,CI,DE] z) [FM,Ai,Bo,CI,DG] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbab : t4abbab.all (blocked 3 t3) = true := by
  decide +kernel
def t4abba := (n t4abbaa [FM,GU,AA,Cp,DA] t4abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abba : t4abba.all (blocked 3 t3) = true := by
  simp only [t4abba, ReplayTree.all, n, ht4abbaa, ht4abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abbba := (n (n (n (n (n z [FM,Ai,Bo,CI,DK] z) [FM,Ai,Bt,BJ,CI] (n z [FM,Ai,Bu,CI,DJ] z)) [FM,Ai,Bw,BF,CI] (n (n z [FM,Ai,Bw,BJ,CI] z) [FM,Ai,Bw,BJ,Ew] (n z [FM,Ai,Bw,Cd,CI] z))) [FM,Ai,Bw,CI,CZ] (n (n (n z [FM,Ai,Bw,CI,DB] z) [FM,Ai,Bw,CI,DK] (n z [FM,Ai,Bw,CI,DS] z)) [FM,Ai,Bw,CI,Ec] (n (n z [FM,Ai,Bw,CI,FA] z) [FM,Ai,Bw,CI,FJ] z))) [FM,Ai,Bx,CG,DB] (n (n (n (n z [FM,Ai,Bx,CG,DK] z) [FM,Ai,Bx,CI,DG] (n z [FM,Ai,Bx,CI,DK] z)) [FM,Ai,CI,DE,DY] (n (n z [FM,Ai,CI,DE,El] z) [FM,Ai,CI,DE,FD] z)) [FM,Ai,CI,DG,DR] (n (n (n z [FM,Ai,CI,DG,Ea] z) [FM,Ai,CI,DG,El] (n z [FM,Ai,CI,DG,Fy] z)) [FM,Ai,CI,DG,FG] (n (n z [FM,Ai,CI,DK,Fz] z) [FM,Ai,CI,DK,FH] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbba : t4abbba.all (blocked 3 t3) = true := by
  decide +kernel
def t4abbbb := (n (n (n (n (n z [FM,Ax,Bm,Cd,Cp] z) [FM,Ax,Bo,Cp,DK] (n z [FM,Ax,Bw,BJ,Cp] z)) [FM,Ax,Bx,Cp,DB] (n (n z [FM,Ax,Bx,Cp,DK] z) [FM,AA,AO,Cp,DG] z)) [FM,AA,AZ,Cp,Dy] (n (n (n z [FM,AA,Bm,BW,Cp] z) [FM,AA,Bm,Cd,CI] (n z [FM,AA,Bo,Cp,DG] z)) [FM,AA,Bo,CI,DK] (n (n z [FM,AA,Bt,BF,Cp] z) [FM,AA,Bt,BJ,Cp] z))) [FM,AA,Bt,BJ,CI] (n (n (n (n z [FM,AA,Bt,BJ,El] z) [FM,AA,Bt,BJ,Es] (n z [FM,AA,Bt,Cd,Cp] z)) [FM,AA,Bt,Cp,CZ] (n (n z [FM,AA,Bt,Cp,DB] z) [FM,AA,Bt,Cp,Eb] z)) [FM,AA,Bt,Cp,EF] (n (n (n z [FM,AA,Bt,Cp,FI] z) [FM,AA,Bu,Cp,DB] (n z [FM,AA,Bu,Cp,DJ] z)) [FM,AA,Bv,BJ,Cp] (n (n z [FM,AA,Bw,BF,Cp] z) [FM,AA,Bw,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbbb : t4abbbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4abbb := (n t4abbba [FM,Ak,Bm,Cd,CI] t4abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abbb : t4abbb.all (blocked 3 t3) = true := by
  simp only [t4abbb, ReplayTree.all, n, ht4abbba, ht4abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4abb := (n t4abba [FM,Ai,Bo,CI,DJ] t4abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4abb : t4abb.all (blocked 3 t3) = true := by
  simp only [t4abb, ReplayTree.all, n, ht4abba, ht4abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4ab := (n t4aba [FM,GA,Ai,CG,DG] t4abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ab : t4ab.all (blocked 3 t3) = true := by
  simp only [t4ab, ReplayTree.all, n, ht4aba, ht4abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4a := (n t4aa [CQ,Ai,AO,CI,DE] t4ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4a : t4a.all (blocked 3 t3) = true := by
  simp only [t4a, ReplayTree.all, n, ht4aa, ht4ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4baaaa := (n (n (n (n (n z [FM,AA,Bw,BJ,Eh] z) [FM,AA,Bw,Cd,Cp] (n z [FM,AA,Bw,Cp,CZ] z)) [FM,AA,Bw,Cp,DB] (n (n z [FM,AA,Bw,Cp,DK] z) [FM,AA,Bw,Cp,DS] (n z [FM,AA,Bw,Cp,Ec] z))) [FM,AA,Bw,Cp,EF] (n (n (n z [FM,AA,Bw,Cp,FA] z) [FM,AA,Bw,Cp,FJ] (n z [FM,AA,Bx,Co,DB] z)) [FM,AA,Bx,Co,DK] (n (n z [FM,AA,Bx,Cp,Dy] z) [FM,AA,Bx,Cp,DB] z))) [FM,AA,Bx,Cp,DG] (n (n (n (n z [FM,AA,Bx,Cp,DK] z) [FM,AA,Bx,Cp,FB] (n z [FM,AA,Bx,Cp,FK] z)) [FM,AA,Bx,CI,DB] (n (n z [FM,AA,Bx,CI,DK] z) [FM,AA,Bx,DB,El] z)) [FM,AA,Bz,BJ,Cp] (n (n (n z [FM,AA,BC,BJ,Cp] z) [FM,AA,Cp,Dy,Ea] (n z [FM,AA,Cp,Dy,FG] z)) [FM,AA,Cp,DG,DR] (n (n z [FM,AA,Cp,DG,Ea] z) [FM,AA,Cp,DG,Fy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaaa : t4baaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4baaab := (n (n (n (n (n z [FM,Be,Bm,Cd,CI] z) [FM,Be,Bw,BJ,CI] (n z [FM,Bm,Cd,CI,EF] z)) [FM,Bm,Cd,CI,EW] (n (n z [FM,Bm,Cd,CI,Fe] z) [FM,Bo,CI,DK,EF] z)) [FM,Bt,BJ,Cp,Fe] (n (n (n z [FM,Bw,BJ,Cp,Fe] z) [FM,Bw,BJ,CI,EW] (n z [FM,Bw,BJ,CI,Fe] z)) [FU,Gg,GA,Cp,EF] (n (n z [FU,Gg,Ai,BJ,El] z) [FV,Gb,Gg,El,EF] z))) [FW,Gg,Gr,El,EF] (n (n (n (n z [FW,Gg,GA,AA,Co] z) [FW,Gg,GA,CH,EF] (n z [FW,Gg,Ag,BJ,CI] z)) [FW,Gg,Az,BJ,El] (n (n z [FW,Gg,AA,El,EF] z) [FW,Gg,CI,El,EF] z)) [FW,Gq,GA,Cp,EF] (n (n (n z [FW,Gq,Ai,BJ,El] z) [FW,Gr,Ai,DB,El] (n z [FW,Gr,Bo,Cp,EF] z)) [FW,GA,Ai,CI,Dy] (n (n z [FW,GA,AA,Cp,Dy] z) [FW,Ai,Bm,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaab : t4baaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4baaa := (n t4baaaa [FM,AA,Cp,DG,FG] t4baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaa : t4baaa.all (blocked 3 t3) = true := by
  simp only [t4baaa, ReplayTree.all, n, ht4baaaa, ht4baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4baaba := (n (n (n (n (n z [FW,AA,Bm,BJ,Cp] z) [FW,AA,Bo,Cp,DB] (n z [FX,Gq,GA,Cp,EF] z)) [FX,Gq,Ai,BJ,El] (n (n z [Gb,Gg,Ag,CI,CZ] z) [Gb,Gg,AA,AO,Co] (n z [Gb,GA,AA,Do,Dy] z))) [Gb,Ai,AO,CI,Dy] (n (n (n z [Gb,Ai,Bm,CI,CZ] z) [Gb,AA,AO,Cp,Dy] (n z [Gb,AA,Bm,Cp,CZ] z)) [Gb,Be,Bm,BJ,CI] (n (n z [Gc,Gg,GU,AA,BF] z) [Gc,Gp,GA,AA,BF] z))) [Ge,Gg,Gv,Cd,CI] (n (n (n (n z [Ge,Gp,Gv,BJ,CI] z) [Gg,Gp,Ag,CI,CZ] (n z [Gg,Gp,AA,AO,Co] z)) [Gg,Gv,Ai,CI,Dd] (n (n z [Gg,Gv,Ai,CI,Dh] z) [Gg,Gv,Be,CI,Dk] z)) [Gg,Gv,CI,Dk,Fw] (n (n (n z [Gg,GA,Ai,Cf,Do] z) [Gg,GA,Ai,Cf,Dq] (n z [Gg,GA,Ai,Cf,Dt] z)) [Gg,GA,Ai,Cf,Dv] (n (n z [Gg,GA,Ai,Ch,Dt] z) [Gg,GA,Ai,CE,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baaba : t4baaba.all (blocked 3 t3) = true := by
  decide +kernel
def t4baabb := (n (n (n (n (n z [Gg,GA,Ai,CI,Dd] z) [Gg,GA,Ai,CI,De] (n z [Gg,GA,Ai,CI,Df] z)) [Gg,GA,Ai,CI,Dh] (n (n z [Gg,GA,Ai,CI,Dj] z) [Gg,GA,Ai,CI,Ds] z)) [Gg,GA,Ai,CI,Du] (n (n (n z [Gg,GA,Ai,Dd,Fe] z) [Gg,GA,Ai,Dk,Dr] (n z [Gg,GA,Ar,CI,Dh] z)) [Gg,GA,Az,CH,CZ] (n (n z [Gg,GA,AA,Cp,Dd] z) [Gg,GA,AA,Cz,Dn] z))) [Gg,GA,AA,CI,Dd] (n (n (n (n z [Gg,GA,AA,CI,Dh] z) [Gg,GA,Bb,CI,Dk] (n z [Gg,GA,CI,Dd,EF] z)) [Gg,GA,CI,Dd,EK] (n (n z [Gg,GA,CI,Dh,EF] z) [Gg,GA,CI,Dh,EL] z)) [Gg,GI,Ai,CI,CZ] (n (n (n z [Gg,GI,AA,Cp,CV] z) [Gg,GI,AA,CI,CZ] (n z [Gg,GM,Ai,CI,Dh] z)) [Gg,GM,Ar,CI,CZ] (n (n z [Gg,GM,AA,Cp,CV] z) [Gg,GM,AA,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baabb : t4baabb.all (blocked 3 t3) = true := by
  decide +kernel
def t4baab := (n t4baaba [Gg,GA,Ai,CH,Dh] t4baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baab : t4baab.all (blocked 3 t3) = true := by
  simp only [t4baab, ReplayTree.all, n, ht4baaba, ht4baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4baa := (n t4baaa [FW,Ai,Bo,CI,DB] t4baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baa : t4baa.all (blocked 3 t3) = true := by
  simp only [t4baa, ReplayTree.all, n, ht4baaa, ht4baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4babaa := (n (n (n (n (n z [Gg,GP,Ai,CI,CZ] z) [Gg,GP,Ai,CI,Fh] (n z [Gg,GP,Ai,CZ,Ew] z)) [Gg,GP,AA,Cp,CV] (n (n z [Gg,GP,AA,CI,CZ] z) [Gg,GP,Be,CI,CZ] (n z [Gg,GP,CI,CZ,EW] z))) [Gg,GP,CI,CZ,Fe] (n (n (n z [Gg,GR,Ai,CI,CZ] z) [Gg,GU,Ai,CG,CZ] (n z [Gg,GU,Ai,CG,Dn] z)) [Gg,GU,Ai,CI,Dd] (n (n z [Gg,GU,Ai,CI,Dh] z) [Gg,GU,Ar,CI,CZ] z))) [Gg,GU,Ax,Cp,CZ] (n (n (n (n z [Gg,GU,AA,AO,Co] z) [Gg,GU,AA,Co,Dn] (n z [Gg,GU,AA,Cp,CV] z)) [Gg,GU,AA,Cp,CX] (n (n z [Gg,GU,AA,Cp,Dn] z) [Gg,GU,AA,Cw,CZ] z)) [Gg,GU,AA,CI,CV] (n (n (n z [Gg,GU,AA,CI,CZ] z) [Gg,GU,AA,CV,EW] (n z [Gg,GU,AA,CV,Fe] z)) [Gg,GU,Cp,CV,EP] (n (n z [Gg,GW,Ai,Cp,CZ] z) [Gg,GW,AA,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babaa : t4babaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4babab := (n (n (n (n (n z [Gg,GW,Be,BJ,Cp] z) [Gg,GW,Bg,BJ,Cp] (n z [Gg,GW,Bk,BJ,Cp] z)) [Gg,GW,Bl,BJ,Cp] (n (n z [Gg,GY,Az,Cp,CZ] z) [Gg,GY,AA,Cp,CZ] z)) [Gg,Ha,AA,Cp,CZ] (n (n (n z [Gg,Ha,Bk,BJ,Cp] z) [Gg,Hb,AA,Cp,CZ] (n z [Gg,Ag,As,CI,CZ] z)) [Gg,Ag,Bc,Cd,CI] (n (n z [Gg,Ag,Cd,CI,CZ] z) [Gg,Ag,CI,CZ,Dk] z))) [Gg,Ai,As,CI,CZ] (n (n (n (n z [Gg,Ai,AH,CI,Dk] z) [Gg,Ai,AL,BR,CI] (n z [Gg,Ai,AL,BW,CI] z)) [Gg,Ai,AL,Ca,CI] (n (n z [Gg,Ai,AL,Cd,CI] z) [Gg,Ai,AL,Cd,Ew] z)) [Gg,Ai,AL,CI,Dk] (n (n (n z [Gg,Ai,AL,CI,DK] z) [Gg,Ai,AL,CI,Ec] (n z [Gg,Ai,AL,CI,Fo] z)) [Gg,Ai,AN,Cd,CI] (n (n z [Gg,Ai,AO,Cd,CG] z) [Gg,Ai,AO,Cf,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babab : t4babab.all (blocked 3 t3) = true := by
  decide +kernel
def t4baba := (n t4babaa [Gg,GW,AO,Cp,EF] t4babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4baba : t4baba.all (blocked 3 t3) = true := by
  simp only [t4baba, ReplayTree.all, n, ht4babaa, ht4babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4babba := (n (n (n (n (n z [Gg,Ai,AO,Ch,CI] z) [Gg,Ai,AO,Ck,CH] (n z [Gg,Ai,AO,Ck,CI] z)) [Gg,Ai,AO,Cm,CI] (n (n z [Gg,Ai,AO,Cz,CG] z) [Gg,Ai,AO,CG,DK] (n z [Gg,Ai,AO,CH,Dk] z))) [Gg,Ai,AO,CI,Dd] (n (n (n z [Gg,Ai,AO,CI,Dg] z) [Gg,Ai,AO,CI,Dh] (n z [Gg,Ai,AO,CI,Dk] z)) [Gg,Ai,AO,CI,DP] (n (n z [Gg,Ai,AR,BJ,CI] z) [Gg,Ai,AT,CI,Dh] z))) [Gg,Ai,AX,CI,CZ] (n (n (n (n z [Gg,Ai,AX,CI,Fh] z) [Gg,Ai,Bc,Cd,CI] (n z [Gg,Ai,Bo,CI,Dd] z)) [Gg,Ai,Bo,CI,Dh] (n (n z [Gg,Ai,Bw,CI,CZ] z) [Gg,Ai,Cf,CZ,El] z)) [Gg,Ai,CI,Dd,DY] (n (n (n z [Gg,Ai,CI,Dd,El] z) [Gg,Ai,CI,Dd,Fl] (n z [Gg,Ai,CI,Dg,Fg] z)) [Gg,Ai,CI,Dh,El] (n (n z [Gg,Ai,CI,Dk,Fs] z) [Gg,Ao,AO,Cd,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babba : t4babba.all (blocked 3 t3) = true := by
  decide +kernel
def t4babbb := (n (n (n (n (n z [Gg,As,Bc,BJ,CI] z) [Gg,Aw,AO,BJ,Cp] (n z [Gg,Ax,AO,Cd,Cp] z)) [Gg,Ax,Bc,Cd,Cp] (n (n z [Gg,Ax,Bx,Cp,CZ] z) [Gg,Az,AO,BJ,CH] z)) [Gg,Az,AT,BJ,Cp] (n (n (n z [Gg,Az,AZ,Cp,CZ] z) [Gg,AA,AL,BW,Cp] (n z [Gg,AA,AL,Cd,CI] z)) [Gg,AA,AO,AZ,Co] (n (n z [Gg,AA,AO,BR,Cp] z) [Gg,AA,AO,BR,CI] z))) [Gg,AA,AO,BW,Cp] (n (n (n (n z [Gg,AA,AO,BW,CI] z) [Gg,AA,AO,BW,Do] (n z [Gg,AA,AO,BW,EW] z)) [Gg,AA,AO,BW,Fe] (n (n z [Gg,AA,AO,BZ,Cp] z) [Gg,AA,AO,Ca,Cy] z)) [Gg,AA,AO,Ca,CI] (n (n (n z [Gg,AA,AO,Cd,Cy] z) [Gg,AA,AO,Cd,CI] (n z [Gg,AA,AO,Co,Cz] z)) [Gg,AA,AO,Cp,Cz] (n (n z [Gg,AA,AO,Cp,Dg] z) [Gg,AA,AO,Cp,DG] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babbb : t4babbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4babb := (n t4babba [Gg,As,Ax,Cp,CZ] t4babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4babb : t4babb.all (blocked 3 t3) = true := by
  simp only [t4babb, ReplayTree.all, n, ht4babba, ht4babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bab := (n t4baba [Gg,Ai,AO,Cf,CI] t4babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bab : t4bab.all (blocked 3 t3) = true := by
  simp only [t4bab, ReplayTree.all, n, ht4baba, ht4babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4ba := (n t4baa [Gg,GP,Ai,CI,CV] t4bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4ba : t4ba.all (blocked 3 t3) = true := by
  simp only [t4ba, ReplayTree.all, n, ht4baa, ht4bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbaaa := (n (n (n (n (n z [Gg,AA,AO,CI,DK] z) [Gg,AA,AR,BF,Cp] (n z [Gg,AA,AR,BJ,Cp] z)) [Gg,AA,AR,BJ,CI] (n (n z [Gg,AA,AR,BJ,El] z) [Gg,AA,AR,BJ,Es] (n z [Gg,AA,AR,Cd,Cp] z))) [Gg,AA,AR,Cp,CZ] (n (n (n z [Gg,AA,AR,Cp,DB] z) [Gg,AA,AR,Cp,Eb] (n z [Gg,AA,AR,Cp,EF] z)) [Gg,AA,AR,Cp,Fn] (n (n z [Gg,AA,AS,BJ,Cp] z) [Gg,AA,AT,BF,Cp] z))) [Gg,AA,AT,BJ,Cp] (n (n (n (n z [Gg,AA,AT,BJ,Cy] z) [Gg,AA,AT,BJ,CI] (n z [Gg,AA,AT,BJ,El] z)) [Gg,AA,AT,BJ,Et] (n (n z [Gg,AA,AT,Ca,Cp] z) [Gg,AA,AT,Cd,Cp] z)) [Gg,AA,AT,Cp,CZ] (n (n (n z [Gg,AA,AT,Cp,Dh] z) [Gg,AA,AT,Cp,DB] (n z [Gg,AA,AT,Cp,EF] z)) [Gg,AA,AW,BJ,Cp] (n (n z [Gg,AA,AX,Cp,CZ] z) [Gg,AA,AX,Cp,Fh] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaaa : t4bbaaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbaab := (n (n (n (n (n z [Gg,AA,AZ,BF,Do] z) [Gg,AA,AZ,BF,Fs] (n z [Gg,AA,AZ,BJ,Dl] z)) [Gg,AA,AZ,Cp,CT] (n (n z [Gg,AA,AZ,Cp,CV] z) [Gg,AA,AZ,Cp,CZ] z)) [Gg,AA,AZ,Cp,Fw] (n (n (n z [Gg,AA,AZ,CI,CZ] z) [Gg,AA,Bi,BJ,Cp] (n z [Gg,AA,Bj,BJ,Cp] z)) [Gg,AA,Bx,Cp,CV] (n (n z [Gg,AA,Bx,CI,CZ] z) [Gg,AA,BE,Cp,CZ] z))) [Gg,AA,BW,Cp,Fg] (n (n (n (n z [Gg,AA,Cp,CV,Ea] z) [Gg,AA,Cp,CV,Fm] (n z [Gg,AA,Cp,Dg,Fg] z)) [Gg,AL,Cd,CI,EW] (n (n z [Gg,AL,Cd,CI,Fe] z) [Gg,AO,BW,Cp,EP] z)) [Gg,AR,BJ,Cp,Fe] (n (n (n z [Gg,AZ,Bh,BJ,Cp] z) [Gj,GU,AA,Cp,CZ] (n z [Gj,Ai,AO,Cd,CI] z)) [Gk,GA,Ai,Cd,Dr] (n (n z [Gk,GA,Bb,Cd,CI] z) [Gk,GU,AA,BJ,Dl] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaab : t4bbaab.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbaa := (n t4bbaaa [Gg,AA,AY,BJ,Cp] t4bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaa : t4bbaa.all (blocked 3 t3) = true := by
  simp only [t4bbaa, ReplayTree.all, n, ht4bbaaa, ht4bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbaba := (n (n (n (n (n z [Gm,Gv,Ai,CI,CZ] z) [Gm,GA,Ai,CI,CV] (n z [Gm,GA,Ai,CI,CZ] z)) [Gm,GA,Ai,CI,Dh] (n (n z [Gm,GA,Ar,CI,CZ] z) [Gm,GA,AA,Cp,CV] (n z [Gm,GA,AA,CI,CZ] z))) [Gm,GA,CI,CZ,EF] (n (n (n z [Gm,GM,Ai,CI,CZ] z) [Gm,GU,Ai,CI,CZ] (n z [Gm,Ai,AL,BJ,CI] z)) [Gm,Ai,AO,CI,CZ] (n (n z [Gm,Ai,Bo,CI,CZ] z) [Gm,Ai,Bu,CI,CZ] z))) [Gm,Ai,CI,CZ,El] (n (n (n (n z [Gm,AA,AL,BJ,Cp] z) [Gm,AA,AO,BF,Cp] (n z [Gm,AA,AO,BJ,Cp] z)) [Gm,AA,AO,BJ,Cy] (n (n z [Gm,AA,AO,BJ,CI] z) [Gm,AA,AO,BJ,El] z)) [Gm,AA,AO,Ca,Cp] (n (n (n z [Gm,AA,AO,Cd,Cp] z) [Gm,AA,AO,Cp,CZ] (n z [Gm,AA,AO,Cp,DB] z)) [Gm,AA,AO,Cp,DJ] (n (n z [Gm,AA,AO,Cp,EF] z) [Gm,AA,AT,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbaba : t4bbaba.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbabb := (n (n (n (n (n z [Go,AA,AO,BJ,Cp] z) [Gp,Gv,Ai,CI,CV] (n z [Gp,Gv,AA,Cp,CV] z)) [Gp,Gv,Be,CI,CZ] (n (n z [Gp,GA,Ai,BP,Dt] z) [Gp,GA,Ai,CG,Dn] z)) [Gp,GA,Ai,CI,CU] (n (n (n z [Gp,GA,Ai,CI,CV] z) [Gp,GA,Ai,CI,CW] (n z [Gp,GA,Ai,CI,Dd] z)) [Gp,GA,Ai,CI,Dn] (n (n z [Gp,GA,Ai,CI,Ds] z) [Gp,GA,Ai,CV,Fe] z))) [Gp,GA,Ai,CZ,Dr] (n (n (n (n z [Gp,GA,AA,Co,Dn] z) [Gp,GA,AA,Cp,CV] (n z [Gp,GA,AA,Cp,Dn] z)) [Gp,GA,AA,CI,CV] (n (n z [Gp,GA,AA,CV,EW] z) [Gp,GA,AA,CV,Fe] z)) [Gp,GA,Bb,CI,CZ] (n (n (n z [Gp,GA,Cp,CV,EP] z) [Gp,GA,CI,CV,EA] (n z [Gp,GF,Bk,BJ,Cp] z)) [Gp,GU,Ai,CI,CV] (n (n z [Gp,GU,AA,Cp,CV] z) [Gp,Ag,Bc,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbabb : t4bbabb.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbab := (n t4bbaba [Gn,GA,Ai,CI,CZ] t4bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbab : t4bbab.all (blocked 3 t3) = true := by
  simp only [t4bbab, ReplayTree.all, n, ht4bbaba, ht4bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bba := (n t4bbaa [Gk,GU,Bh,BJ,Cp] t4bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bba : t4bba.all (blocked 3 t3) = true := by
  simp only [t4bba, ReplayTree.all, n, ht4bbaa, ht4bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbbaa := (n (n (n (n (n z [Gp,Ai,AH,CI,CZ] z) [Gp,Ai,AL,BF,CI] (n z [Gp,Ai,AL,BJ,CI] z)) [Gp,Ai,AL,BJ,Ew] (n (n z [Gp,Ai,AL,Cd,CI] z) [Gp,Ai,AL,CI,CZ] (n z [Gp,Ai,AL,CI,DB] z))) [Gp,Ai,AL,CI,DK] (n (n (n z [Gp,Ai,AL,CI,DS] z) [Gp,Ai,AL,CI,Fh] (n z [Gp,Ai,AO,CG,DB] z)) [Gp,Ai,AO,CI,CV] (n (n z [Gp,Ai,AO,CI,CZ] z) [Gp,Ai,AO,CI,DD] z))) [Gp,Ai,Bc,BJ,CI] (n (n (n (n z [Gp,Ai,Bm,CI,CZ] z) [Gp,Ai,Bo,CI,CV] (n z [Gp,Ai,Bo,CI,CZ] z)) [Gp,Ai,Bs,CI,CZ] (n (n z [Gp,Ai,Bx,CI,CV] z) [Gp,Ai,CI,CV,DR] z)) [Gp,Ai,CI,CV,El] (n (n (n z [Gp,Ai,CI,CV,Fg] z) [Gp,Ai,CI,CZ,Fs] (n z [Gp,Ai,CI,CZ,Fz] z)) [Gp,Ax,Bc,BJ,Cp] (n (n z [Gp,Ax,Bo,Cp,CZ] z) [Gp,AA,AI,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbaa : t4bbbaa.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbbab := (n (n (n (n (n z [Gp,AA,AL,BJ,Cp] z) [Gp,AA,AL,BJ,CI] (n z [Gp,AA,AL,BJ,Eh] z)) [Gp,AA,AL,Cd,Cp] (n (n z [Gp,AA,AL,Cp,CZ] z) [Gp,AA,AL,Cp,DB] z)) [Gp,AA,AL,Cp,DK] (n (n (n z [Gp,AA,AL,Cp,DS] z) [Gp,AA,AL,Cp,EF] (n z [Gp,AA,AL,Cp,Fh] z)) [Gp,AA,AM,BJ,Cp] (n (n z [Gp,AA,AO,BF,Do] z) [Gp,AA,AO,BJ,Dl] z))) [Gp,AA,AO,Co,DB] (n (n (n (n z [Gp,AA,AO,Cp,CT] z) [Gp,AA,AO,Cp,CV] (n z [Gp,AA,AO,Cp,CZ] z)) [Gp,AA,AO,Cp,Dy] (n (n z [Gp,AA,AO,Cp,DB] z) [Gp,AA,AO,Cp,DD] z)) [Gp,AA,AO,Cp,Fw] (n (n (n z [Gp,AA,AO,Cp,FB] z) [Gp,AA,AO,CI,CZ] (n z [Gp,AA,AO,CI,DB] z)) [Gp,AA,AO,DB,El] (n (n z [Gp,AA,AR,BJ,Cp] z) [Gp,AA,Bc,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbab : t4bbbab.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbba := (n t4bbbaa [Gp,AA,AL,BF,Cp] t4bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbba : t4bbba.all (blocked 3 t3) = true := by
  simp only [t4bbba, ReplayTree.all, n, ht4bbbaa, ht4bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbbba := (n (n (n (n (n z [Gp,AA,Bo,Cp,CV] z) [Gp,AA,Bo,CI,CZ] (n z [Gp,AA,Bs,Cp,CZ] z)) [Gp,AA,Bx,Cp,CV] (n (n z [Gp,AA,Cp,CV,DR] z) [Gp,AA,Cp,CV,Fg] z)) [Gp,AL,BJ,Cp,Fe] (n (n (n z [Gp,AL,BJ,CI,EW] z) [Gp,AL,BJ,CI,Fe] (n z [Gp,AO,Bh,BJ,Cp] z)) [Gp,Bo,CI,CZ,EF] (n (n z [Gq,GA,Ai,Cp,Dh] z) [Gq,GA,Ai,CH,CZ] z))) [Gq,GA,Ai,CI,CZ] (n (n (n (n z [Gq,GA,Az,Cp,CZ] z) [Gq,GA,AA,Cp,CZ] (n z [Gq,GY,Ai,Cp,CZ] z)) [Gq,Ai,AO,BJ,CH] (n (n z [Gq,Ai,AO,BJ,CI] z) [Gq,Ai,AO,Ck,Cp] z)) [Gq,Ai,AT,BJ,Cp] (n (n (n z [Gq,Az,AO,BJ,Cp] z) [Gq,AA,AO,BJ,Cp] (n z [Gr,Ai,AO,CI,DK] z)) [Gr,Ai,AT,Cp,DB] (n (n z [Gr,Ai,Bo,Cp,Dh] z) [Gr,Ai,Bx,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbba : t4bbbba.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbbbb := (n (n (n (n (n z [Gr,AA,Bx,Cp,CZ] z) [Gu,GA,Ai,BJ,Dr] (n z [Gu,GA,AA,BJ,Dl] z)) [Gu,GA,Bb,BJ,CI] (n (n z [Gu,GA,Bh,BJ,Cp] z) [GA,Ai,CI,CV,DG] z)) [GA,Ai,CI,CZ,DE] (n (n (n z [GA,Ai,CI,CZ,DL] z) [GA,Ai,CI,Dd,DE] (n z [GA,AA,Cp,CV,DG] z)) [GP,Ai,Bm,CI,CZ] (n (n z [GU,AA,AO,Cp,Dy] z) [GU,AA,Cp,CV,Dy] z))) [Ai,AL,Bm,Cd,CI] (n (n (n (n z [Ai,AL,Bw,BJ,CI] z) [Ai,Bm,Bw,CI,CZ] (n z [Ai,Bm,Cd,CI,CZ] z)) [Ai,Bm,CI,CZ,Dk] (n (n z [Ai,Bo,CI,CZ,DK] z) [AA,AL,Bw,BJ,Cp] z)) [AA,AO,AZ,Cp,Dy] (n (n (n z [AA,AO,Bt,BJ,Cp] z) [AA,AO,Bx,Cp,DB] (n z [AA,AO,Bz,BJ,Cp] z)) [AA,AO,BW,Cp,Dy] (n (n z [AA,AO,Cp,Dy,DG] z) [AA,AR,Bt,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbbb : t4bbbbb.all (blocked 3 t3) = true := by
  decide +kernel
def t4bbbb := (n t4bbbba [Gr,AA,AO,Cp,DK] t4bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbbb : t4bbbb.all (blocked 3 t3) = true := by
  simp only [t4bbbb, ReplayTree.all, n, ht4bbbba, ht4bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bbb := (n t4bbba [Gp,AA,Bi,BJ,Cp] t4bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bbb : t4bbb.all (blocked 3 t3) = true := by
  simp only [t4bbb, ReplayTree.all, n, ht4bbba, ht4bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4bb := (n t4bba [Gp,Ag,Bo,CI,CZ] t4bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4bb : t4bb.all (blocked 3 t3) = true := by
  simp only [t4bb, ReplayTree.all, n, ht4bba, ht4bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4b := (n t4ba [Gg,AA,AO,CI,Dk] t4bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4b : t4b.all (blocked 3 t3) = true := by
  simp only [t4b, ReplayTree.all, n, ht4ba, ht4bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t4 := (n t4a [FM,AA,Bw,BJ,CI] t4b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht4 : t4.all (blocked 3 t3) = true := by
  simp only [t4, ReplayTree.all, n, ht4a, ht4b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s4 : sound 4 t4 := layer_sound s3 ht4
def t5aaaaaaa := (n (n (n (n (n z [Ay,AJ,FM,Gg,El,EF] z) [Ay,BB,FX,Gg,El,EF] z) [Ay,Gg,GU,AA,Cp,CZ] (n (n z [Ay,Gg,Ai,AO,Cd,CI] z) [AJ,CQ,FM,Gg,Eh,EF] z)) [AJ,CQ,FM,Gg,El,EA] (n (n (n z [AJ,CQ,FM,Gg,El,EF] z) [AJ,CQ,FM,Gg,El,EL] z) [AJ,CQ,FM,Gg,Et,EF] (n z [AJ,CQ,FM,Gm,El,EF] z))) [AJ,CQ,FM,Ai,Dy,El] (n (n (n (n z [AJ,CQ,FM,Bm,Cp,EF] z) [AJ,CQ,FW,Gg,El,EF] z) [AJ,CQ,Gg,Ag,Cp,CZ] (n (n z [AJ,CQ,Gg,Ai,AO,Co] z) [AJ,CQ,Gg,Ai,CZ,Eh] z)) [AJ,CQ,Gg,AO,Cp,EA] (n (n (n z [AJ,CQ,Gg,AO,El,EF] z) [AJ,CQ,Gg,CZ,El,EF] z) [AJ,CQ,Ai,AO,Cp,Dy] (n z [AJ,CQ,Ai,Bm,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaaa : t5aaaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaaab := (n (n (n (n (n z [AJ,FL,Gg,GA,Cp,EF] z) [AJ,FL,Gg,Ai,BJ,El] z) [AJ,FM,Gg,Gr,El,EF] (n (n z [AJ,FM,Gg,GA,AA,Co] z) [AJ,FM,Gg,GA,Cw,EF] z)) [AJ,FM,Gg,Ag,BJ,CI] (n (n (n z [AJ,FM,Gg,Ao,BJ,El] z) [AJ,FM,Gg,AA,El,EF] z) [AJ,FM,Gg,CI,El,EF] (n z [AJ,FM,Gj,GA,Cp,EF] z))) [AJ,FM,Gj,Ai,BJ,El] (n (n (n (n z [AJ,FM,Gr,Ai,DB,El] z) [AJ,FM,Gr,Bo,Cp,EF] z) [AJ,FM,GA,Ai,CI,Dy] (n (n z [AJ,FM,GA,AA,Cp,Dy] z) [AJ,FM,Ai,Bm,BJ,CI] z)) [AJ,FM,Ai,Bo,CI,DB] (n (n (n z [AJ,FM,AA,Bm,BJ,Cp] z) [AJ,FM,AA,Bo,Cp,DB] z) [AJ,Gg,Gv,Ai,CI,CZ] (n z [AJ,Gg,GA,Ai,Cw,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaab : t5aaaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaaa := (n t5aaaaaaa [AJ,DI,FM,Gg,El,EF] t5aaaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaa : t5aaaaaa.all (blocked 4 t4) = true := by
  simp only [t5aaaaaa, ReplayTree.all, n, ht5aaaaaaa, ht5aaaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaaaba := (n (n (n (n (n z [AJ,Gg,GA,Ai,CI,CZ] z) [AJ,Gg,GA,Ai,CI,Dh] z) [AJ,Gg,GA,Ar,CI,CZ] (n (n z [AJ,Gg,GA,AA,Cp,CV] z) [AJ,Gg,GA,AA,CI,CZ] z)) [AJ,Gg,GA,CI,CZ,EF] (n (n (n z [AJ,Gg,GM,Ai,CI,CZ] z) [AJ,Gg,GU,Ai,CI,CZ] z) [AJ,Gg,Ai,AL,BJ,CI] (n z [AJ,Gg,Ai,AO,CI,CZ] z))) [AJ,Gg,Ai,Bo,CI,CZ] (n (n (n (n z [AJ,Gg,Ai,CI,CZ,El] z) [AJ,Gg,Ao,AO,BJ,Cp] z) [AJ,Gg,AA,AL,BJ,Cp] (n (n z [AJ,Gg,AA,AO,BF,Cp] z) [AJ,Gg,AA,AO,BJ,Cp] z)) [AJ,Gg,AA,AO,BJ,Cy] (n (n (n z [AJ,Gg,AA,AO,BJ,CI] z) [AJ,Gg,AA,AO,BJ,El] z) [AJ,Gg,AA,AO,Ca,Cp] (n z [AJ,Gg,AA,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaaba : t5aaaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaabb := (n (n (n (n (n z [AJ,Gg,AA,AO,Cp,DB] z) [AJ,Gg,AA,AO,Cp,EF] z) [AJ,Gg,AA,AT,BJ,Cp] (n (n z [AJ,Gj,GA,Ai,Cp,CZ] z) [AJ,Gj,Ai,AO,BJ,Cp] z)) [AJ,Gm,GA,Ai,CI,CZ] (n (n (n z [AJ,Gm,AA,AO,BJ,Cp] z) [AJ,Gr,Ai,AO,Cp,DB] z) [AJ,Gr,Ai,Bo,Cp,CZ] (n z [AU,CQ,FM,Gg,El,EF] z))) [AU,Gg,GA,Ai,CI,CZ] (n (n (n (n z [AU,Gg,AA,AO,BJ,Cp] z) [Bf,CQ,FM,Gg,El,EF] z) [Bf,Gg,GA,Ai,CI,CZ] (n z [Bf,Gg,AA,AO,BJ,Cp] z)) [Bq,CQ,FM,Gg,El,EF] (n (n (n z [Bq,Gg,GA,Ai,CI,CZ] z) [Bq,Gg,AA,AO,BJ,Cp] z) [BB,CF,FM,Gg,El,EF] (n z [BB,CQ,FL,Gg,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaabb : t5aaaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaab := (n t5aaaaaba [AJ,Gg,AA,AO,Cp,CZ] t5aaaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaab : t5aaaaab.all (blocked 4 t4) = true := by
  simp only [t5aaaaab, ReplayTree.all, n, ht5aaaaaba, ht5aaaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaaa := (n t5aaaaaa [AJ,Gg,GA,Ai,CI,CV] t5aaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaa : t5aaaaa.all (blocked 4 t4) = true := by
  simp only [t5aaaaa, ReplayTree.all, n, ht5aaaaaa, ht5aaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaabaa := (n (n (n (n (n z [BB,CQ,FM,Gg,Ai,Eg] z) [BB,CQ,FM,Gg,Cp,Ez] z) [BB,CQ,FM,Gg,DQ,EW] (n (n z [BB,CQ,FM,Gg,DQ,EY] z) [BB,CQ,FM,Gg,DQ,Fa] z)) [BB,CQ,FM,Gg,DQ,Fb] (n (n (n z [BB,CQ,FM,Gg,Eg,EF] z) [BB,CQ,FM,Gg,Eh,EA] z) [BB,CQ,FM,Gg,Eh,EF] (n z [BB,CQ,FM,Gg,Eh,Fw] z))) [BB,CQ,FM,Gg,Ei,EF] (n (n (n (n z [BB,CQ,FM,Gg,Ej,EF] z) [BB,CQ,FM,Gg,Ek,EF] z) [BB,CQ,FM,Gg,Ek,EV] (n (n z [BB,CQ,FM,Gg,El,Ez] z) [BB,CQ,FM,Gg,El,EA] z)) [BB,CQ,FM,Gg,El,EC] (n (n (n z [BB,CQ,FM,Gg,El,ED] z) [BB,CQ,FM,Gg,El,EE] z) [BB,CQ,FM,Gg,El,EF] (n z [BB,CQ,FM,Gg,El,EI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabaa : t5aaaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaabab := (n (n (n (n (n z [BB,CQ,FM,Gg,El,EV] z) [BB,CQ,FM,Gg,El,EZ] z) [BB,CQ,FM,Gg,El,Fu] (n (n z [BB,CQ,FM,Gg,Eo,EF] z) [BB,CQ,FM,Gg,Et,EF] z)) [BB,CQ,FM,Gg,EA,Fs] (n (n (n z [BB,CQ,FM,Gg,EE,ET] z) [BB,CQ,FM,Gg,EF,ET] z) [BB,CQ,FM,Gg,EF,EU] (n z [BB,CQ,FM,Gg,EF,Fq] z))) [BB,CQ,FM,Gj,El,EF] (n (n (n (n z [BB,CQ,FM,Gm,El,EF] z) [BB,CQ,FM,Gv,Dy,EW] z) [BB,CQ,FM,GA,Dy,EV] (n z [BB,CQ,FM,GA,Dz,EV] z)) [BB,CQ,FM,GA,Dz,EZ] (n (n (n z [BB,CQ,FM,Ag,Cp,Dy] z) [BB,CQ,FM,Ai,Bm,Co] z) [BB,CQ,FM,Ai,Cp,Fx] (n z [BB,CQ,FM,Ai,Dy,Eh] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabab : t5aaaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaaba := (n t5aaaabaa [BB,CQ,FM,Gg,El,EL] t5aaaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaaba : t5aaaaba.all (blocked 4 t4) = true := by
  simp only [t5aaaaba, ReplayTree.all, n, ht5aaaabaa, ht5aaaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaabba := (n (n (n (n (n z [BB,CQ,FM,Ai,Dy,El] z) [BB,CQ,FM,Ai,Dy,Fs] z) [BB,CQ,FM,Ai,DA,El] (n (n z [BB,CQ,FM,Ai,El,Fx] z) [BB,CQ,FM,Bm,BF,EW] z)) [BB,CQ,FM,Bm,BJ,ET] (n (n (n z [BB,CQ,FM,Bm,Cp,EA] z) [BB,CQ,FM,Bm,Cp,EE] z) [BB,CQ,FM,Bm,Cp,EF] (n z [BB,CQ,FM,Bm,Cp,Fw] z))) [BB,CQ,FM,Bm,Eh,EF] (n (n (n (n z [BB,CQ,FM,Bm,El,EF] z) [BB,CQ,FM,Bn,Cp,EF] z) [BB,CQ,FM,Bp,BJ,ET] (n (n z [BB,CQ,FM,Bp,BJ,EU] z) [BB,CQ,FM,Cp,EF,Fx] z)) [BB,CQ,FM,Dy,El,EA] (n (n (n z [BB,CQ,FM,Dy,El,EF] z) [BB,CQ,FM,El,EF,Fx] z) [BB,CQ,FN,Gg,El,EF] (n z [BB,CQ,FP,Gg,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabba : t5aaaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaabbb := (n (n (n (n (n z [BB,CQ,FR,Gg,El,EF] z) [BB,CQ,FW,Gg,El,EF] z) [BB,CQ,Gc,Gg,El,EF] (n (n z [BB,CQ,Gc,GA,Dz,EF] z) [BB,CQ,Ge,Gg,El,EF] z)) [BB,CQ,Ge,Bp,BJ,El] (n (n (n z [BB,CQ,Gg,Gv,Cp,Dw] z) [BB,CQ,Gg,Gv,CP,CZ] z) [BB,CQ,Gg,Gv,CV,EW] (n z [BB,CQ,Gg,GA,Dn,EV] z))) [BB,CQ,Gg,Ag,Cp,CV] (n (n (n (n z [BB,CQ,Gg,Ag,Cp,CZ] z) [BB,CQ,Gg,Ag,Cp,Fv] z) [BB,CQ,Gg,Ag,CI,CZ] (n z [BB,CQ,Gg,Ag,CZ,ET] z)) [BB,CQ,Gg,Ai,AL,Co] (n (n (n z [BB,CQ,Gg,Ai,AO,Co] z) [BB,CQ,Gg,Ai,Ba,BF] z) [BB,CQ,Gg,Ai,Co,Fr] (n z [BB,CQ,Gg,Ai,Cp,Ff] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabbb : t5aaaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaaabb := (n t5aaaabba [BB,CQ,FQ,Gg,El,EF] t5aaaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaabb : t5aaaabb.all (blocked 4 t4) = true := by
  simp only [t5aaaabb, ReplayTree.all, n, ht5aaaabba, ht5aaaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaab := (n t5aaaaba [BB,CQ,FM,Ai,Dy,Ek] t5aaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaab : t5aaaab.all (blocked 4 t4) = true := by
  simp only [t5aaaab, ReplayTree.all, n, ht5aaaaba, ht5aaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaa := (n t5aaaaa [BB,CQ,FM,Gg,Ag,Co] t5aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaa : t5aaaa.all (blocked 4 t4) = true := by
  simp only [t5aaaa, ReplayTree.all, n, ht5aaaaa, ht5aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabaaa := (n (n (n (n (n z [BB,CQ,Gg,Ai,CY,El] z) [BB,CQ,Gg,Ai,CZ,Eh] z) [BB,CQ,Gg,Ai,CZ,Ej] (n (n z [BB,CQ,Gg,Ai,CZ,ET] z) [BB,CQ,Gg,Ai,Eh,Fh] z)) [BB,CQ,Gg,AA,AO,Co] (n (n (n z [BB,CQ,Gg,AE,AO,BF] z) [BB,CQ,Gg,AK,Cp,EF] z) [BB,CQ,Gg,AL,BF,EW] (n z [BB,CQ,Gg,AL,Cp,EA] z))) [BB,CQ,Gg,AL,Eh,EF] (n (n (n (n z [BB,CQ,Gg,AL,El,EF] z) [BB,CQ,Gg,AO,Co,EV] z) [BB,CQ,Gg,AO,Cp,EA] (n (n z [BB,CQ,Gg,AO,Cp,ED] z) [BB,CQ,Gg,AO,Cp,EV] z)) [BB,CQ,Gg,AO,Do,EA] (n (n (n z [BB,CQ,Gg,AO,Eh,EF] z) [BB,CQ,Gg,AO,El,EA] z) [BB,CQ,Gg,AO,El,EF] (n z [BB,CQ,Gg,AO,EA,Fs] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabaaa : t5aaabaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabaab := (n (n (n (n (n z [BB,CQ,Gg,Be,CZ,Eh] z) [BB,CQ,Gg,Cp,EA,Fg] z) [BB,CQ,Gg,CV,El,EA] (n (n z [BB,CQ,Gg,CV,El,EF] z) [BB,CQ,Gg,CZ,Eh,EF] z)) [BB,CQ,Gg,CZ,Eh,Fw] (n (n (n z [BB,CQ,Gg,CZ,El,EA] z) [BB,CQ,Gg,CZ,El,EF] z) [BB,CQ,Gg,El,EF,Ff] (n z [BB,CQ,Gg,El,EF,Fj] z))) [BB,CQ,GA,Ai,Dn,Dy] (n (n (n (n z [BB,CQ,GA,Ai,Dn,Dz] z) [BB,CQ,GA,Ai,Dp,Dz] z) [BB,CQ,GA,AE,CZ,Dz] (n z [BB,CQ,Ag,Bm,Cp,CZ] z)) [BB,CQ,Ai,AL,Cp,Dy] (n (n (n z [BB,CQ,Ai,AO,Co,Dy] z) [BB,CQ,Ai,AO,Cp,Dy] z) [BB,CQ,Ai,AO,Cp,DA] (n z [BB,CQ,Ai,AO,Cv,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabaab : t5aaabaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabaa := (n t5aaabaaa [BB,CQ,Gg,Bc,BJ,ET] t5aaabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabaa : t5aaabaa.all (blocked 4 t4) = true := by
  simp only [t5aaabaa, ReplayTree.all, n, ht5aaabaaa, ht5aaabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaababa := (n (n (n (n (n z [BB,CQ,Ai,AO,Do,Dy] z) [BB,CQ,Ai,AO,Dy,El] z) [BB,CQ,Ai,AO,Dy,EW] (n (n z [BB,CQ,Ai,AO,Dy,Fs] z) [BB,CQ,Ai,Bm,Cp,CV] z)) [BB,CQ,Ai,Bm,Cp,CZ] (n (n (n z [BB,CQ,Ai,Bm,Cp,Fh] z) [BB,CQ,Ai,Bm,CI,CZ] z) [BB,CQ,Ai,Bm,CZ,Eh] (n z [BB,CQ,Ai,Bn,Cp,CZ] z))) [BB,CQ,Ai,Cp,Dy,Fg] (n (n (n (n z [BB,CQ,Ai,CV,Dy,El] z) [BB,CQ,Ai,CZ,Dy,El] z) [BB,CQ,Ak,Bm,Cp,CZ] (n (n z [BB,CQ,AA,AO,Cp,Dy] z) [BB,CQ,AA,Bm,Cp,CZ] z)) [BB,CQ,AL,Bm,Cp,EF] (n (n (n z [BB,CQ,AO,Bm,Cp,EF] z) [BB,CQ,AO,Bp,BJ,CP] z) [BB,CQ,AO,Cp,Dy,EA] (n z [BB,CQ,Bc,Bm,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaababa : t5aaababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaababb := (n (n (n (n (n z [BB,CQ,Bd,Bp,BJ,Cp] z) [BB,CQ,Be,Bm,Cp,CZ] z) [BB,CQ,Bm,Cp,CZ,EF] (n (n z [BB,CQ,Bm,Cp,CZ,EW] z) [BB,CQ,Bm,Cp,CZ,Fw] z)) [BB,Db,FM,Gg,El,EF] (n (n (n z [BB,Dm,FM,Gg,El,EF] z) [BB,DT,Gg,AA,AO,BF] z) [BB,EB,FM,Gg,El,EF] (n z [BB,EB,Gg,Ai,AO,BF] z))) [BB,EM,Gg,Gv,CI,CZ] (n (n (n (n z [BB,Ft,FM,Gg,El,EF] z) [BB,Ft,Gg,Gv,Cp,CZ] z) [BB,FM,FV,Gg,El,EF] (n z [BB,FM,Gg,Gv,AA,Co] z)) [BB,FM,Gg,Gv,BF,Fe] (n (n (n z [BB,FM,Gg,Gv,BJ,CS] z) [BB,FM,Gg,Gv,CI,CM] z) [BB,FM,Gg,GA,AA,Co] (n z [BB,FM,Gg,GA,AG,BF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaababb : t5aaababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabab := (n t5aaababa [BB,CQ,Bc,Bp,BJ,Cp] t5aaababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabab : t5aaabab.all (blocked 4 t4) = true := by
  simp only [t5aaabab, ReplayTree.all, n, ht5aaababa, ht5aaababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaaba := (n t5aaabaa [BB,CQ,Ai,AO,CI,Dy] t5aaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaaba : t5aaaba.all (blocked 4 t4) = true := by
  simp only [t5aaaba, ReplayTree.all, n, ht5aaabaa, ht5aaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabbaa := (n (n (n (n (n z [BB,FM,Gg,GA,CH,EF] z) [BB,FM,Gg,GA,CI,EE] z) [BB,FM,Gg,GU,AA,Co] (n (n z [BB,FM,Gg,GX,Eh,EF] z) [BB,FM,Gg,GX,El,EF] z)) [BB,FM,Gg,Ad,AA,BF] (n (n (n z [BB,FM,Gg,Ag,BF,CI] z) [BB,FM,Gg,Ag,BJ,CI] z) [BB,FM,Gg,Ag,BJ,Fc] (n z [BB,FM,Gg,Ag,Cd,CI] z))) [BB,FM,Gg,Ag,CI,CZ] (n (n (n (n z [BB,FM,Gg,Ag,CI,DB] z) [BB,FM,Gg,Ag,CI,EE] z) [BB,FM,Gg,Ai,CG,Ek] (n (n z [BB,FM,Gg,Ai,CI,DQ] z) [BB,FM,Gg,Ai,DS,Ew] z)) [BB,FM,Gg,Ax,Cp,EE] (n (n (n z [BB,FM,Gg,Az,BJ,El] z) [BB,FM,Gg,AA,AO,Co] z) [BB,FM,Gg,AA,Bo,Co] (n z [BB,FM,Gg,AA,BJ,Ek] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbaa : t5aaabbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabbab := (n (n (n (n (n z [BB,FM,Gg,AA,Cp,DQ] z) [BB,FM,Gg,AA,DB,Ek] z) [BB,FM,Gg,AA,DQ,El] (n (n z [BB,FM,Gg,AA,DS,Eh] z) [BB,FM,Gg,AA,DS,El] z)) [BB,FM,Gg,AA,Eh,EF] (n (n (n z [BB,FM,Gg,AA,El,EA] z) [BB,FM,Gg,AA,El,EF] z) [BB,FM,Gg,AA,El,FB] (n z [BB,FM,Gg,Bo,CI,EE] z))) [BB,FM,Gg,Cg,El,EA] (n (n (n (n z [BB,FM,Gg,Cg,El,EF] z) [BB,FM,Gg,Cp,DR,EP] z) [BB,FM,Gg,CI,DQ,EF] (n z [BB,FM,Gg,CI,DR,EA] z)) [BB,FM,Gg,CI,DR,EF] (n (n (n z [BB,FM,Gg,CI,Eh,EF] z) [BB,FM,Gg,CI,El,EA] z) [BB,FM,Gg,CI,El,EF] (n z [BB,FM,Gg,CI,EF,Fz] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbab : t5aaabbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabba := (n t5aaabbaa [BB,FM,Gg,AA,Co,Ek] t5aaabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabba : t5aaabba.all (blocked 4 t4) = true := by
  simp only [t5aaabba, ReplayTree.all, n, ht5aaabbaa, ht5aaabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabbba := (n (n (n (n (n z [BB,FM,Gg,Eh,Ew,EF] z) [BB,FM,Gg,El,EA,EP] z) [BB,FM,Gg,El,EF,Fe] (n (n z [BB,FM,Gp,GA,AA,Co] z) [BB,FM,Gp,Ag,BJ,CI] z)) [BB,FM,Gv,Ai,CI,Dy] (n (n (n z [BB,FM,Gv,AA,Cp,Dy] z) [BB,FM,GA,Ai,CG,Dy] z) [BB,FM,GA,Ai,CI,Dy] (n z [BB,FM,GA,Ai,CI,DA] z))) [BB,FM,GA,Ai,CI,DC] (n (n (n (n z [BB,FM,GA,Ai,CI,DE] z) [BB,FM,GA,Ai,CI,DG] z) [BB,FM,GA,Ai,Dy,Fe] (n (n z [BB,FM,GA,AA,Co,Dy] z) [BB,FM,GA,AA,Cp,Dy] z)) [BB,FM,GA,AA,Cp,DA] (n (n (n z [BB,FM,GA,AA,Cp,DG] z) [BB,FM,GA,AA,Cv,Dy] z) [BB,FM,GA,AA,CI,Dy] (n z [BB,FM,GA,AA,Do,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbba : t5aaabbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabbbb := (n (n (n (n (n z [BB,FM,GA,AA,Dy,EW] z) [BB,FM,GA,AA,Dy,Fe] z) [BB,FM,GA,Cp,Dy,EP] (n (n z [BB,FM,GA,CI,Dy,EA] z) [BB,FM,GA,CI,Dy,EF] z)) [BB,FM,GU,Ai,CI,Dy] (n (n (n z [BB,FM,GU,AA,Cp,Dy] z) [BB,FM,GX,Bm,Cp,EF] z) [BB,FM,Ag,Bm,BJ,CI] (n z [BB,FM,Ag,Bo,CI,DB] z))) [BB,FM,Ai,AA,Dy,El] (n (n (n (n z [BB,FM,Ai,AO,CI,Dy] z) [BB,FM,Ai,Bm,BF,CI] z) [BB,FM,Ai,Bm,BJ,CI] (n z [BB,FM,Ai,Bm,BJ,Ew] z)) [BB,FM,Ai,Bm,Cd,CI] (n (n (n z [BB,FM,Ai,Bm,CI,CZ] z) [BB,FM,Ai,Bm,CI,DB] z) [BB,FM,Ai,Bm,CI,DS] (n z [BB,FM,Ai,Bm,CI,FA] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbbb : t5aaabbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aaabbb := (n t5aaabbba [BB,FM,GA,AA,Dy,El] t5aaabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabbb : t5aaabbb.all (blocked 4 t4) = true := by
  simp only [t5aaabbb, ReplayTree.all, n, ht5aaabbba, ht5aaabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaabb := (n t5aaabba [BB,FM,Gg,Ef,El,EF] t5aaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaabb : t5aaabb.all (blocked 4 t4) = true := by
  simp only [t5aaabb, ReplayTree.all, n, ht5aaabba, ht5aaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaab := (n t5aaaba [BB,FM,Gg,GA,Co,Fd] t5aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaab : t5aaab.all (blocked 4 t4) = true := by
  simp only [t5aaab, ReplayTree.all, n, ht5aaaba, ht5aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaa := (n t5aaaa [BB,CQ,Gg,Ai,CV,Eh] t5aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaa : t5aaa.all (blocked 4 t4) = true := by
  simp only [t5aaa, ReplayTree.all, n, ht5aaaa, ht5aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabaaaa := (n (n (n (n (n z [BB,FM,Ai,Bo,CG,DB] z) [BB,FM,Ai,Bo,CI,Dy] z) [BB,FM,Ai,Bo,CI,DB] (n (n z [BB,FM,Ai,Bo,CI,DK] z) [BB,FM,Ai,Bw,BJ,CI] z)) [BB,FM,Ai,Bx,CI,DB] (n (n (n z [BB,FM,Ai,Bx,CI,DK] z) [BB,FM,Ai,Cg,Dy,El] z) [BB,FM,Ai,CI,Dy,DR] (n z [BB,FM,Ai,CI,Dy,El] z))) [BB,FM,Ai,CI,Dy,Fy] (n (n (n (n z [BB,FM,Ai,CI,DB,Fz] z) [BB,FM,Ak,Bm,BJ,CI] z) [BB,FM,Ax,Bm,BJ,Cp] (n (n z [BB,FM,Ax,Bo,Cp,DB] z) [BB,FM,AA,AO,Cp,Dy] z)) [BB,FM,AA,Bm,BF,Cp] (n (n (n z [BB,FM,AA,Bm,BJ,Cp] z) [BB,FM,AA,Bm,BJ,CI] z) [BB,FM,AA,Bm,BJ,Eh] (n z [BB,FM,AA,Bm,BJ,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaaa : t5aabaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaaab := (n (n (n (n (n z [BB,FM,AA,Bm,Cp,CZ] z) [BB,FM,AA,Bm,Cp,DB] z) [BB,FM,AA,Bm,Cp,DS] (n (n z [BB,FM,AA,Bm,Cp,EF] z) [BB,FM,AA,Bm,Cp,FA] z)) [BB,FM,AA,Bn,BJ,Cp] (n (n (n z [BB,FM,AA,Bo,Co,DB] z) [BB,FM,AA,Bo,Cp,Dy] z) [BB,FM,AA,Bo,Cp,DB] (n z [BB,FM,AA,Bo,Cp,DK] z))) [BB,FM,AA,Bo,Cp,FB] (n (n (n (n z [BB,FM,AA,Bo,CI,DB] z) [BB,FM,AA,Bo,DB,El] z) [BB,FM,AA,Br,BJ,Cp] (n z [BB,FM,AA,Bt,BJ,Cp] z)) [BB,FM,AA,Bw,BJ,Cp] (n (n (n z [BB,FM,AA,Bx,Cp,DB] z) [BB,FM,AA,Bx,Cp,DK] z) [BB,FM,AA,Cp,Dy,DR] (n z [BB,FM,AA,Cp,Dy,Fy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaab : t5aabaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaaa := (n t5aabaaaa [BB,FM,AA,Bm,Cd,Cp] t5aabaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaa : t5aabaaa.all (blocked 4 t4) = true := by
  simp only [t5aabaaa, ReplayTree.all, n, ht5aabaaaa, ht5aabaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabaaba := (n (n (n (n (n z [BB,FM,Bm,BJ,Cp,Fe] z) [BB,FM,Bm,BJ,CI,EF] z) [BB,FM,Bm,BJ,CI,EW] (n (n z [BB,FM,Bm,BJ,CI,Fe] z) [BB,FM,Bm,Cp,CI,EF] z)) [BB,FM,Bo,CI,DB,EF] (n (n (n z [BB,FX,Gj,GA,Cp,EF] z) [BB,FX,Gj,Ai,BJ,El] z) [BB,Gc,Gg,GA,AA,BF] (n z [BB,Ge,Gg,Gv,BJ,CI] z))) [BB,Gg,Gv,Ai,CI,CV] (n (n (n (n z [BB,Gg,Gv,Ai,CI,CZ] z) [BB,Gg,Gv,Ai,CI,Fh] z) [BB,Gg,Gv,Ai,CZ,Ew] (n (n z [BB,Gg,Gv,Ak,CI,CZ] z) [BB,Gg,Gv,AA,Cp,CV] z)) [BB,Gg,Gv,AA,CI,CZ] (n (n (n z [BB,Gg,Gv,Be,CI,CZ] z) [BB,Gg,Gv,CI,CZ,EF] z) [BB,Gg,Gv,CI,CZ,EW] (n z [BB,Gg,Gv,CI,CZ,Fe] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaaba : t5aabaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaabb := (n (n (n (n (n z [BB,Gg,Gx,Ai,CI,CZ] z) [BB,Gg,Gy,Ai,CI,CZ] z) [BB,Gg,Gz,Ai,CI,CZ] (n (n z [BB,Gg,GA,Ag,CI,CZ] z) [BB,Gg,GA,Ai,BP,Dt] z)) [BB,Gg,GA,Ai,CG,CZ] (n (n (n z [BB,Gg,GA,Ai,CG,Dn] z) [BB,Gg,GA,Ai,CH,CZ] z) [BB,Gg,GA,Ai,CI,CU] (n z [BB,Gg,GA,Ai,CI,CV] z))) [BB,Gg,GA,Ai,CI,CW] (n (n (n (n z [BB,Gg,GA,Ai,CI,CX] z) [BB,Gg,GA,Ai,CI,CY] z) [BB,Gg,GA,Ai,CI,CZ] (n z [BB,Gg,GA,Ai,CI,Da] z)) [BB,Gg,GA,Ai,CI,Dd] (n (n (n z [BB,Gg,GA,Ai,CI,Dh] z) [BB,Gg,GA,Ai,CI,Dn] z) [BB,Gg,GA,Ai,CI,Dp] (n z [BB,Gg,GA,Ai,CI,Dw] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaabb : t5aabaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabaab := (n t5aabaaba [BB,Gg,Gv,CI,CZ,Fw] t5aabaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaab : t5aabaab.all (blocked 4 t4) = true := by
  simp only [t5aabaab, ReplayTree.all, n, ht5aabaaba, ht5aabaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabaa := (n t5aabaaa [BB,FM,Be,Bm,BJ,CI] t5aabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabaa : t5aabaa.all (blocked 4 t4) = true := by
  simp only [t5aabaa, ReplayTree.all, n, ht5aabaaa, ht5aabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aababaa := (n (n (n (n (n z [BB,Gg,GA,Ai,CS,CZ] z) [BB,Gg,GA,Ai,CV,Fe] z) [BB,Gg,GA,Ai,CZ,Dr] (n (n z [BB,Gg,GA,Ai,CZ,Ew] z) [BB,Gg,GA,Aj,CI,CZ] z)) [BB,Gg,GA,Al,CI,CZ] (n (n (n z [BB,Gg,GA,Am,CI,CZ] z) [BB,Gg,GA,Ao,CI,CZ] z) [BB,Gg,GA,Ar,CI,CZ] (n z [BB,Gg,GA,Ax,Cp,CZ] z))) [BB,Gg,GA,AA,AO,Co] (n (n (n (n z [BB,Gg,GA,AA,Co,Dn] z) [BB,Gg,GA,AA,Cp,CV] z) [BB,Gg,GA,AA,Cp,CX] (n (n z [BB,Gg,GA,AA,Cp,Dn] z) [BB,Gg,GA,AA,Cw,CZ] z)) [BB,Gg,GA,AA,CI,CV] (n (n (n z [BB,Gg,GA,AA,CI,CZ] z) [BB,Gg,GA,AA,CV,EW] z) [BB,Gg,GA,AA,CV,Fe] (n z [BB,Gg,GA,AE,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababaa : t5aababaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababab := (n (n (n (n (n z [BB,Gg,GA,Cp,CV,EP] z) [BB,Gg,GA,CI,CV,EA] z) [BB,Gg,GA,CI,CV,EF] (n (n z [BB,Gg,GA,CI,CZ,EA] z) [BB,Gg,GA,CI,CZ,EF] z)) [BB,Gg,GA,CI,CZ,EH] (n (n (n z [BB,Gg,GA,CI,CZ,ER] z) [BB,Gg,GB,Ai,CI,CZ] z) [BB,Gg,GC,Ai,CI,CZ] (n z [BB,Gg,GD,Ai,CI,CZ] z))) [BB,Gg,GE,Ai,CI,CZ] (n (n (n (n z [BB,Gg,GF,AA,Cp,CZ] z) [BB,Gg,GF,Bk,BJ,Cp] z) [BB,Gg,GG,Ai,CI,CZ] (n z [BB,Gg,GG,AA,Cp,CZ] z)) [BB,Gg,GM,Ai,CI,CZ] (n (n (n z [BB,Gg,GP,Ai,CI,CZ] z) [BB,Gg,GU,Ai,CI,CV] z) [BB,Gg,GU,Ai,CI,CZ] (n z [BB,Gg,GU,AA,Cp,CV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababab : t5aababab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababa := (n t5aababaa [BB,Gg,GA,Bb,CI,CZ] t5aababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababa : t5aababa.all (blocked 4 t4) = true := by
  simp only [t5aababa, ReplayTree.all, n, ht5aababaa, ht5aababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aababba := (n (n (n (n (n z [BB,Gg,GX,Ai,Cp,Fh] z) [BB,Gg,GX,Ai,CZ,Eh] z) [BB,Gg,GX,AL,Cp,EF] (n (n z [BB,Gg,GX,AO,Cp,EF] z) [BB,Gg,Ad,Ai,CI,CZ] z)) [BB,Gg,Ag,Ai,CI,CZ] (n (n (n z [BB,Gg,Ag,Ax,Cp,CZ] z) [BB,Gg,Ag,Bc,BJ,CI] z) [BB,Gg,Ag,Bo,CI,CZ] (n z [BB,Gg,Ag,BJ,CI,CZ] z))) [BB,Gg,Ag,Cp,CI,CZ] (n (n (n (n z [BB,Gg,Ag,CI,CZ] z) [BB,Gg,Ah,Ai,CI,CZ] z) [BB,Gg,Ai,AA,AO,Co] (n (n z [BB,Gg,Ai,AH,CI,CZ] z) [BB,Gg,Ai,AL,BF,CI] z)) [BB,Gg,Ai,AL,BJ,CI] (n (n (n z [BB,Gg,Ai,AL,BJ,Ew] z) [BB,Gg,Ai,AL,Cd,CI] z) [BB,Gg,Ai,AL,CI,CZ] (n z [BB,Gg,Ai,AL,CI,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababba : t5aababba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababbb := (n (n (n (n (n z [BB,Gg,Ai,AL,CI,Fh] z) [BB,Gg,Ai,AN,BJ,CI] z) [BB,Gg,Ai,AO,BJ,CG] (n (n z [BB,Gg,Ai,AO,BP,CI] z) [BB,Gg,Ai,AO,BQ,CI] z)) [BB,Gg,Ai,AO,Co,CG] (n (n (n z [BB,Gg,Ai,AO,CG,DB] z) [BB,Gg,Ai,AO,CI,CV] z) [BB,Gg,Ai,AO,CI,CZ] (n z [BB,Gg,Ai,AO,CI,Dk] z))) [BB,Gg,Ai,AO,CI,DD] (n (n (n (n z [BB,Gg,Ai,AZ,CI,CZ] z) [BB,Gg,Ai,Bc,BJ,CI] z) [BB,Gg,Ai,Bm,CI,CZ] (n z [BB,Gg,Ai,Bo,CI,CV] z)) [BB,Gg,Ai,Bo,CI,CZ] (n (n (n z [BB,Gg,Ai,Bs,CI,CZ] z) [BB,Gg,Ai,Bx,CI,CZ] z) [BB,Gg,Ai,Cg,Cp,Fg] (n z [BB,Gg,Ai,Cg,CV,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababbb : t5aababbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aababb := (n t5aababba [BB,Gg,Ai,AL,CI,DS] t5aababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aababb : t5aababb.all (blocked 4 t4) = true := by
  simp only [t5aababb, ReplayTree.all, n, ht5aababba, ht5aababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabab := (n t5aababa [BB,Gg,GU,AA,CI,CZ] t5aababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabab : t5aabab.all (blocked 4 t4) = true := by
  simp only [t5aabab, ReplayTree.all, n, ht5aababa, ht5aababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aaba := (n t5aabaa [BB,Gg,GA,Ai,CI,Fh] t5aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aaba : t5aaba.all (blocked 4 t4) = true := by
  simp only [t5aaba, ReplayTree.all, n, ht5aabaa, ht5aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbaaa := (n (n (n (n (n z [BB,Gg,Ai,CI,CV,DR] z) [BB,Gg,Ai,CI,CV,El] z) [BB,Gg,Ai,CI,CV,Fg] (n (n z [BB,Gg,Ai,CI,CZ,DR] z) [BB,Gg,Ai,CI,CZ,DV] z)) [BB,Gg,Ai,CI,CZ,Eh] (n (n (n z [BB,Gg,Ai,CI,CZ,El] z) [BB,Gg,Ai,CI,CZ,Ev] z) [BB,Gg,Ai,CI,CZ,Fs] (n z [BB,Gg,Ai,CI,CZ,Fz] z))) [BB,Gg,Ai,CZ,Eh,Ew] (n (n (n (n z [BB,Gg,Ao,AO,BJ,CI] z) [BB,Gg,Ax,AO,BJ,Cp] z) [BB,Gg,Ax,Bc,BJ,Cp] (n (n z [BB,Gg,Ax,Bo,Cp,CZ] z) [BB,Gg,Az,AO,BJ,Cp] z)) [BB,Gg,AA,AI,BJ,Cp] (n (n (n z [BB,Gg,AA,AK,BJ,Cp] z) [BB,Gg,AA,AL,BF,Cp] z) [BB,Gg,AA,AL,BJ,Cp] (n z [BB,Gg,AA,AL,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaaa : t5aabbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbaab := (n (n (n (n (n z [BB,Gg,AA,AL,BJ,El] z) [BB,Gg,AA,AL,Cd,Cp] z) [BB,Gg,AA,AL,Cp,CZ] (n (n z [BB,Gg,AA,AL,Cp,DB] z) [BB,Gg,AA,AL,Cp,DS] z)) [BB,Gg,AA,AL,Cp,EF] (n (n (n z [BB,Gg,AA,AL,Cp,Fh] z) [BB,Gg,AA,AM,BJ,Cp] z) [BB,Gg,AA,AN,BJ,Cp] (n z [BB,Gg,AA,AO,BF,Cp] z))) [BB,Gg,AA,AO,BF,Cv] (n (n (n (n z [BB,Gg,AA,AO,BF,CI] z) [BB,Gg,AA,AO,BF,Do] z) [BB,Gg,AA,AO,BF,El] (n z [BB,Gg,AA,AO,BF,EW] z)) [BB,Gg,AA,AO,BF,Fe] (n (n (n z [BB,Gg,AA,AO,BF,Fs] z) [BB,Gg,AA,AO,BG,Cp] z) [BB,Gg,AA,AO,BH,Cp] (n z [BB,Gg,AA,AO,BI,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaab : t5aabbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbaa := (n t5aabbaaa [BB,Gg,AA,AL,BJ,Eh] t5aabbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaa : t5aabbaa.all (blocked 4 t4) = true := by
  simp only [t5aabbaa, ReplayTree.all, n, ht5aabbaaa, ht5aabbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbaba := (n (n (n (n (n z [BB,Gg,AA,AO,BJ,Cp] z) [BB,Gg,AA,AO,BJ,Cq] z) [BB,Gg,AA,AO,BJ,Cr] (n (n z [BB,Gg,AA,AO,BJ,Cs] z) [BB,Gg,AA,AO,BJ,Cw] z)) [BB,Gg,AA,AO,BJ,Cy] (n (n (n z [BB,Gg,AA,AO,BJ,CI] z) [BB,Gg,AA,AO,BJ,CP] z) [BB,Gg,AA,AO,BJ,Dl] (n z [BB,Gg,AA,AO,BJ,Eh] z))) [BB,Gg,AA,AO,BJ,El] (n (n (n (n z [BB,Gg,AA,AO,BJ,En] z) [BB,Gg,AA,AO,BJ,Ey] z) [BB,Gg,AA,AO,BK,Cp] (n (n z [BB,Gg,AA,AO,BL,Cp] z) [BB,Gg,AA,AO,BN,Cp] z)) [BB,Gg,AA,AO,BO,Cp] (n (n (n z [BB,Gg,AA,AO,BQ,Cp] z) [BB,Gg,AA,AO,BW,Cp] z) [BB,Gg,AA,AO,Ca,Cp] (n z [BB,Gg,AA,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbaba : t5aabbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbabb := (n (n (n (n (n z [BB,Gg,AA,AO,Co] z) [BB,Gg,AA,AO,Co,Cp] z) [BB,Gg,AA,AO,Co,DB] (n (n z [BB,Gg,AA,AO,Cp,Ct] z) [BB,Gg,AA,AO,Cp,CM] z)) [BB,Gg,AA,AO,Cp,CT] (n (n (n z [BB,Gg,AA,AO,Cp,CV] z) [BB,Gg,AA,AO,Cp,CZ] z) [BB,Gg,AA,AO,Cp,Dk] (n z [BB,Gg,AA,AO,Cp,Dy] z))) [BB,Gg,AA,AO,Cp,DB] (n (n (n (n z [BB,Gg,AA,AO,Cp,DD] z) [BB,Gg,AA,AO,Cp,DK] z) [BB,Gg,AA,AO,Cp,DS] (n z [BB,Gg,AA,AO,Cp,DW] z)) [BB,Gg,AA,AO,Cp,EA] (n (n (n z [BB,Gg,AA,AO,Cp,EF] z) [BB,Gg,AA,AO,Cp,EO] z) [BB,Gg,AA,AO,Cp,Fw] (n z [BB,Gg,AA,AO,Cp,FB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbabb : t5aabbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbab := (n t5aabbaba [BB,Gg,AA,AO,Cd,CI] t5aabbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbab : t5aabbab.all (blocked 4 t4) = true := by
  simp only [t5aabbab, ReplayTree.all, n, ht5aabbaba, ht5aabbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabba := (n t5aabbaa [BB,Gg,AA,AO,BJ,Co] t5aabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabba : t5aabba.all (blocked 4 t4) = true := by
  simp only [t5aabba, ReplayTree.all, n, ht5aabbaa, ht5aabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbbaa := (n (n (n (n (n z [BB,Gg,AA,AO,CI,DB] z) [BB,Gg,AA,AO,DB,El] z) [BB,Gg,AA,AO,El,EF] (n (n z [BB,Gg,AA,AP,BJ,Cp] z) [BB,Gg,AA,AR,BJ,Cp] z)) [BB,Gg,AA,AT,BJ,Cp] (n (n (n z [BB,Gg,AA,AZ,Cp,CZ] z) [BB,Gg,AA,Ba,BJ,Cp] z) [BB,Gg,AA,Bc,BJ,Cp] (n z [BB,Gg,AA,Bd,BJ,Cp] z))) [BB,Gg,AA,Bo,Cp,CV] (n (n (n (n z [BB,Gg,AA,Bo,CI,CZ] z) [BB,Gg,AA,Bs,Cp,CZ] z) [BB,Gg,AA,BF,Cp,Fg] (n (n z [BB,Gg,AA,BJ,Cp,Fg] z) [BB,Gg,AA,Cp,CV,DR] z)) [BB,Gg,AA,Cp,CV,Fg] (n (n (n z [BB,Gg,AG,AO,BJ,Cp] z) [BB,Gg,AL,BJ,Cp,Fe] z) [BB,Gg,AL,BJ,CI,EW] (n z [BB,Gg,AL,BJ,CI,Fe] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbaa : t5aabbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbbab := (n (n (n (n (n z [BB,Gg,AO,BF,Cp,EP] z) [BB,Gg,AO,BJ,Cp,EP] z) [BB,Gg,AO,Cg,Cp,EA] (n (n z [BB,Gg,AO,Cp,EA,EP] z) [BB,Gg,Bo,CI,CZ,EF] z)) [BB,Gg,CI,CZ,El,EF] (n (n (n z [BB,Gh,GA,Ai,CI,CZ] z) [BB,Gi,AA,AO,BJ,Cp] z) [BB,Gj,GA,Ai,CI,CZ] (n z [BB,Gj,GA,AA,Cp,CZ] z))) [BB,Gj,Ai,AO,BJ,CI] (n (n (n (n z [BB,Gj,AA,AO,BJ,Cp] z) [BB,Gk,GA,Ai,BJ,Dr] z) [BB,Gk,GA,AA,BJ,Dl] (n z [BB,Gk,GA,Bb,BJ,CI] z)) [BB,Gk,GA,Bh,BJ,Cp] (n (n (n z [BB,Gm,GA,Ai,CI,CZ] z) [BB,Gm,AA,AO,BJ,Cp] z) [BB,Gp,GA,Ai,CI,CV] (n z [BB,Gp,GA,AA,Cp,CV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbab : t5aabbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbba := (n t5aabbbaa [BB,Gg,AO,Bh,BJ,Cp] t5aabbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbba : t5aabbba.all (blocked 4 t4) = true := by
  simp only [t5aabbba, ReplayTree.all, n, ht5aabbbaa, ht5aabbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbbba := (n (n (n (n (n z [BB,Gp,Ai,AO,CI,CZ] z) [BB,Gp,Ai,Bo,CI,CZ] z) [BB,Gp,AA,AL,BJ,Cp] (n (n z [BB,Gp,AA,AO,Cp,CZ] z) [BB,Gp,AA,AO,Cp,DB] z)) [BB,Gr,Ai,AO,CI,DB] (n (n (n z [BB,Gr,Ai,Bo,CI,CZ] z) [BB,Gr,AA,AO,Cp,DB] z) [BB,Gr,AA,Bo,Cp,CZ] (n z [BB,Gv,Ai,Bm,CI,CZ] z))) [BB,GA,Ai,Bm,CI,CZ] (n (n (n (n z [BB,GA,Ai,CI,CV,Dy] z) [BB,GA,Ai,CI,CZ,Dy] z) [BB,GA,Ai,CI,CZ,DC] (n (n z [BB,GA,AA,AO,Cp,Dy] z) [BB,GA,AA,Cp,CV,Dy] z)) [BB,GX,Ai,Bm,Cp,CZ] (n (n (n z [BB,Ai,AA,AO,Cp,Dy] z) [BB,Ai,AL,Bm,BJ,CI] z) [BB,Ai,AO,Cg,Cp,Dy] (n z [BB,Ai,Bm,BJ,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbba : t5aabbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbbbb := (n (n (n (n (n z [BB,Ai,Bm,CI,CZ] z) [BB,Ai,Bo,Bp,CI,CZ] z) [BB,Ai,Bo,CI,CZ,DB] (n (n z [BB,AA,AL,Bm,BJ,Cp] z) [BB,AA,AO,Bm,BJ,Cp] z)) [BB,AA,AO,Bo,Cp,DB] (n (n (n z [BB,AA,AO,Br,BJ,Cp] z) [BB,AA,AO,BF,Cp,Dy] z) [BB,AA,AO,BJ,Cp,Dy] (n z [BB,AA,AO,Cp,Dy] z))) [BB,AA,AO,Cp,Dz,DB] (n (n (n (n z [BM,CQ,FM,Gg,El,EF] z) [BM,Gg,AA,AO,BJ,Cp] z) [BX,CQ,FM,Gg,El,EF] (n z [BX,Gg,GA,Ai,CI,CZ] z)) [BX,Gg,AA,AO,BJ,Cp] (n (n (n z [Cj,CQ,FM,Gg,El,EF] z) [Cj,Gg,GA,Ai,CI,CZ] z) [Cu,CQ,FM,Gg,El,EF] (n z [Cu,Gg,GA,Ai,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbbb : t5aabbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5aabbbb := (n t5aabbbba [BB,Ai,Bm,Cp,CI,CZ] t5aabbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbbb : t5aabbbb.all (blocked 4 t4) = true := by
  simp only [t5aabbbb, ReplayTree.all, n, ht5aabbbba, ht5aabbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabbb := (n t5aabbba [BB,Gp,Ai,AL,BJ,CI] t5aabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabbb : t5aabbb.all (blocked 4 t4) = true := by
  simp only [t5aabbb, ReplayTree.all, n, ht5aabbba, ht5aabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aabb := (n t5aabba [BB,Gg,AA,AO,CI,CZ] t5aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aabb : t5aabb.all (blocked 4 t4) = true := by
  simp only [t5aabb, ReplayTree.all, n, ht5aabba, ht5aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aab := (n t5aaba [BB,Gg,Ai,Cg,CZ,El] t5aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aab : t5aab.all (blocked 4 t4) = true := by
  simp only [t5aab, ReplayTree.all, n, ht5aaba, ht5aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aa := (n t5aaa [BB,FM,Ai,Bn,BJ,CI] t5aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aa : t5aa.all (blocked 4 t4) = true := by
  simp only [t5aa, ReplayTree.all, n, ht5aaa, ht5aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaaaaa := (n (n (n (n (n z [CF,CQ,FM,Gg,El,EF] z) [CF,FE,Gg,GA,Cp,EF] z) [CF,FE,Gg,Ai,BJ,El] (n (n z [CF,FM,Gb,Gg,El,EF] z) [CF,FM,Gg,Gv,Cp,EF] z)) [CF,FM,Gg,GA,Ai,Co] (n (n (n z [CF,FM,Gg,GA,Cp,EA] z) [CF,FM,Gg,GA,Cp,EF] z) [CF,FM,Gg,GA,Cp,EQ] (n z [CF,FM,Gg,GA,CH,EF] z))) [CF,FM,Gg,GA,El,EF] (n (n (n (n z [CF,FM,Gg,GY,Cp,EF] z) [CF,FM,Gg,Ag,BJ,Cp] z) [CF,FM,Gg,Ai,BF,El] (n (n z [CF,FM,Gg,Ai,BJ,Eh] z) [CF,FM,Gg,Ai,BJ,El] z)) [CF,FM,Gg,Ai,BJ,Ex] (n (n (n z [CF,FM,Gg,Ai,Ck,El] z) [CF,FM,Gg,Ai,DB,El] z) [CF,FM,Gg,Ai,El,EF] (n z [CF,FM,Gg,Az,BJ,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaaa : t5abaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaaab := (n (n (n (n (n z [CF,FM,Gg,BJ,El,EF] z) [CF,FM,Gg,Cp,El,EF] z) [CF,FM,Gg,El,EF] (n (n z [CF,FM,Gq,GA,Cp,EF] z) [CF,FM,Gq,Ai,BJ,El] z)) [CF,FM,GA,Ai,Cp,Dy] (n (n (n z [CF,FM,Ai,Bm,BJ,Cp] z) [CF,FM,Ai,Bo,Cp,DB] z) [CF,FW,Gg,GA,Cp,EF] (n z [CF,FW,Gg,Ai,BJ,El] z))) [CF,FX,Gg,GA,Cp,EF] (n (n (n (n z [CF,FX,Gg,Ai,BJ,El] z) [CF,Gg,Gv,Ai,Cp,CZ] z) [CF,Gg,Gv,Be,BJ,Cp] (n z [CF,Gg,GA,Ai,BF,Do] z)) [CF,Gg,GA,Ai,BJ,Dl] (n (n (n z [CF,Gg,GA,Ai,Cp,CT] z) [CF,Gg,GA,Ai,Cp,CV] z) [CF,Gg,GA,Ai,Cp,CZ] (n z [CF,Gg,GA,Ai,Cp,Dh] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaab : t5abaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaaa := (n t5abaaaaa [CF,FM,Gg,Bo,Cp,EF] t5abaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaa : t5abaaaa.all (blocked 4 t4) = true := by
  simp only [t5abaaaa, ReplayTree.all, n, ht5abaaaaa, ht5abaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaaaba := (n (n (n (n (n z [CF,Gg,GA,Ai,CH,CZ] z) [CF,Gg,GA,Ai,CI,CZ] z) [CF,Gg,GA,Az,Cp,CZ] (n (n z [CF,Gg,GA,AA,Cp,CZ] z) [CF,Gg,GA,AO,Cp,EF] z)) [CF,Gg,GA,Bb,BJ,Cp] (n (n (n z [CF,Gg,GA,Be,Cp,EF] z) [CF,Gg,GA,Cp,CZ,EF] z) [CF,Gg,GA,Cp,Do,EF] (n z [CF,Gg,GA,Cp,EF,Fw] z))) [CF,Gg,GU,Ai,Cp,CZ] (n (n (n (n z [CF,Gg,GY,Ai,Cp,CZ] z) [CF,Gg,Ai,AH,BJ,Cp] z) [CF,Gg,Ai,AL,BJ,Cp] (n (n z [CF,Gg,Ai,AO,BF,Cp] z) [CF,Gg,Ai,AO,BJ,Cp] z)) [CF,Gg,Ai,AO,BJ,CH] (n (n (n z [CF,Gg,Ai,AO,BJ,CI] z) [CF,Gg,Ai,AO,BJ,El] z) [CF,Gg,Ai,AO,Cd,Cp] (n z [CF,Gg,Ai,AO,Ck,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaaba : t5abaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaabb := (n (n (n (n (n z [CF,Gg,Ai,AO,Cp,Dk] z) [CF,Gg,Ai,AO,Cp,DB] z) [CF,Gg,Ai,AO,Cp,EF] (n (n z [CF,Gg,Ai,AT,BJ,Cp] z) [CF,Gg,Ai,AZ,Cp,CZ] z)) [CF,Gg,Ai,Be,BJ,El] (n (n (n z [CF,Gg,Ai,Bo,Cp,CZ] z) [CF,Gg,Ai,BJ,Cp,Fs] z) [CF,Gg,Ai,BJ,CZ,El] (n z [CF,Gg,Ai,BJ,Do,El] z))) [CF,Gg,Ai,BJ,El,Fs] (n (n (n (n z [CF,Gg,Ai,Cp,CZ,El] z) [CF,Gg,Az,AO,BJ,Cp] z) [CF,Gg,AA,AO,BJ,Cp] (n z [CF,Gq,GA,Ai,Cp,CZ] z)) [CF,Gq,Ai,AO,BJ,Cp] (n (n (n z [CQ,Dx,FM,Gg,El,EF] z) [CQ,DT,GU,Ai,CZ,Dz] z) [CQ,Eq,FM,Gg,El,EF] (n z [CQ,EM,AO,Bp,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaabb : t5abaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaab := (n t5abaaaba [CF,Gg,Ai,AO,Cp,CZ] t5abaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaab : t5abaaab.all (blocked 4 t4) = true := by
  simp only [t5abaaab, ReplayTree.all, n, ht5abaaaba, ht5abaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaaa := (n t5abaaaa [CF,Gg,GA,Ai,Cp,Fw] t5abaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaa : t5abaaa.all (blocked 4 t4) = true := by
  simp only [t5abaaa, ReplayTree.all, n, ht5abaaaa, ht5abaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaabaa := (n (n (n (n (n z [CQ,FE,Gb,Gg,El,EF] z) [CQ,FM,FT,Gg,El,EF] z) [CQ,FM,FW,Gg,El,EF] (n (n z [CQ,FM,Gb,Gg,Eh,EF] z) [CQ,FM,Gb,Gg,El,EA] z)) [CQ,FM,Gb,Gg,El,EF] (n (n (n z [CQ,FM,Gb,Ai,Dy,El] z) [CQ,FM,Gb,Bm,Cp,EF] z) [CQ,FM,Gg,Gm,El,EF] (n z [CQ,FM,Gg,Gp,Eh,EF] z))) [CQ,FM,Gg,Gp,El,EA] (n (n (n (n z [CQ,FM,Gg,Gp,El,EF] z) [CQ,FM,Gg,Gu,El,EF] z) [CQ,FM,Gg,Gv,BW,EW] (n (n z [CQ,FM,Gg,Gv,Cd,CP] z) [CQ,FM,Gg,GA,Ai,Cx] z)) [CQ,FM,Gg,GA,Cy,EL] (n (n (n z [CQ,FM,Gg,GA,Cz,EV] z) [CQ,FM,Gg,GI,Cp,EF] z) [CQ,FM,Gg,GM,Ai,Co] (n z [CQ,FM,Gg,GM,Cp,EA] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabaa : t5abaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaabab := (n (n (n (n (n z [CQ,FM,Gg,GM,Cp,EL] z) [CQ,FM,Gg,GM,Cy,EF] z) [CQ,FM,Gg,GM,El,EF] (n (n z [CQ,FM,Gg,GM,Et,EF] z) [CQ,FM,Gg,GN,Cp,EF] z)) [CQ,FM,Gg,GP,Ai,Co] (n (n (n z [CQ,FM,Gg,GP,BF,EW] z) [CQ,FM,Gg,GP,Cp,EA] z) [CQ,FM,Gg,GP,Eh,EF] (n z [CQ,FM,Gg,GP,El,EF] z))) [CQ,FM,Gg,GU,Ai,Co] (n (n (n (n z [CQ,FM,Gg,GU,AA,Co] z) [CQ,FM,Gg,GU,AE,BF] z) [CQ,FM,Gg,GU,Co,EV] (n z [CQ,FM,Gg,GU,Cp,EA] z)) [CQ,FM,Gg,GU,Cp,EC] (n (n (n z [CQ,FM,Gg,GU,Cp,EV] z) [CQ,FM,Gg,GU,Do,EA] z) [CQ,FM,Gg,GU,Eh,EF] (n z [CQ,FM,Gg,GU,El,EA] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabab : t5abaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaaba := (n t5abaabaa [CQ,FM,Gg,GM,Cp,EF] t5abaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaaba : t5abaaba.all (blocked 4 t4) = true := by
  simp only [t5abaaba, ReplayTree.all, n, ht5abaabaa, ht5abaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaabba := (n (n (n (n (n z [CQ,FM,Gg,GY,Cp,EF] z) [CQ,FM,Gg,Ag,BW,Cp] z) [CQ,FM,Gg,Ag,Ca,Cp] (n (n z [CQ,FM,Gg,Ag,Cd,Cp] z) [CQ,FM,Gg,Ag,Cd,CI] z)) [CQ,FM,Gg,Ag,Cd,ET] (n (n (n z [CQ,FM,Gg,Ag,Cp,Dk] z) [CQ,FM,Gg,Ag,Cp,DK] z) [CQ,FM,Gg,Ag,Cp,EN] (n z [CQ,FM,Gg,Ai,AZ,Co] z))) [CQ,FM,Gg,Ai,Bx,Co] (n (n (n (n z [CQ,FM,Gg,Ai,BR,El] z) [CQ,FM,Gg,Ai,BW,Eh] z) [CQ,FM,Gg,Ai,Ca,Eh] (n (n z [CQ,FM,Gg,Ai,Ca,El] z) [CQ,FM,Gg,Ai,Ca,Et] z)) [CQ,FM,Gg,Ai,Cb,El] (n (n (n z [CQ,FM,Gg,Ai,Cd,Eh] z) [CQ,FM,Gg,Ai,Cd,Ei] z) [CQ,FM,Gg,Ai,Cd,ET] (n z [CQ,FM,Gg,Ai,Ck,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabba : t5abaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaabbb := (n (n (n (n (n z [CQ,FM,Gg,Ai,Cp,DZ] z) [CQ,FM,Gg,Ai,Dk,Eh] z) [CQ,FM,Gg,Ai,DJ,El] (n (n z [CQ,FM,Gg,Ai,DK,Eh] z) [CQ,FM,Gg,Ai,Ec,Eh] z)) [CQ,FM,Gg,Ap,BJ,Cp] (n (n (n z [CQ,FM,Gg,Ar,BJ,Et] z) [CQ,FM,Gg,Ar,Ca,El] z) [CQ,FM,Gg,As,BJ,ET] (n z [CQ,FM,Gg,AZ,Cp,EA] z))) [CQ,FM,Gg,AZ,El,EF] (n (n (n (n z [CQ,FM,Gg,Be,Cd,Eh] z) [CQ,FM,Gg,Bu,Cp,EF] z) [CQ,FM,Gg,Bx,Cp,EA] (n z [CQ,FM,Gg,Bx,El,EF] z)) [CQ,FM,Gg,BW,El,EA] (n (n (n z [CQ,FM,Gg,BW,El,EF] z) [CQ,FM,Gg,Ca,El,EF] z) [CQ,FM,Gg,Ca,El,EL] (n z [CQ,FM,Gg,Cd,Eh,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabbb : t5abaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abaabb := (n t5abaabba [CQ,FM,Gg,Ai,Co,Eu] t5abaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaabb : t5abaabb.all (blocked 4 t4) = true := by
  simp only [t5abaabb, ReplayTree.all, n, ht5abaabba, ht5abaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaab := (n t5abaaba [CQ,FM,Gg,GU,El,EF] t5abaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaab : t5abaab.all (blocked 4 t4) = true := by
  simp only [t5abaab, ReplayTree.all, n, ht5abaaba, ht5abaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abaa := (n t5abaaa [CQ,Fi,FM,Gg,El,EF] t5abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abaa : t5abaa.all (blocked 4 t4) = true := by
  simp only [t5abaa, ReplayTree.all, n, ht5abaaa, ht5abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababaaa := (n (n (n (n (n z [CQ,FM,Gg,Cd,El,EF] z) [CQ,FM,Gg,Cp,Ea,EA] z) [CQ,FM,Gg,Dk,El,EF] (n (n z [CQ,FM,Gg,DK,El,EF] z) [CQ,FM,Gg,DZ,El,EF] z)) [CQ,FM,Gg,Ed,El,EF] (n (n (n z [CQ,FM,Gk,Gp,El,EF] z) [CQ,FM,Gm,Gv,Cp,EF] z) [CQ,FM,Gm,GA,Ai,Co] (n z [CQ,FM,Gm,GA,Cp,EA] z))) [CQ,FM,Gm,GA,Cp,EF] (n (n (n (n z [CQ,FM,Gm,GA,Cp,EL] z) [CQ,FM,Gm,GA,Cy,EF] z) [CQ,FM,Gm,GA,El,EF] (n (n z [CQ,FM,Gm,GM,Cp,EF] z) [CQ,FM,Gm,Ag,BJ,Cp] z)) [CQ,FM,Gm,Ai,BF,El] (n (n (n z [CQ,FM,Gm,Ai,BJ,Eh] z) [CQ,FM,Gm,Ai,BJ,El] z) [CQ,FM,Gm,Ai,BJ,Et] (n z [CQ,FM,Gm,Ai,Ca,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababaaa : t5ababaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababaab := (n (n (n (n (n z [CQ,FM,Gm,Ai,DJ,El] z) [CQ,FM,Gm,Ai,El,EF] z) [CQ,FM,Gm,Ar,BJ,El] (n (n z [CQ,FM,Gm,Bo,Cp,EF] z) [CQ,FM,Gm,Bu,Cp,EF] z)) [CQ,FM,Gm,BJ,El,EF] (n (n (n z [CQ,FM,Gm,Cp,El,EF] z) [CQ,FM,Gm,El,EF] z) [CQ,FM,Gn,GA,Cp,EF] (n z [CQ,FM,Go,Ai,BJ,El] z))) [CQ,FM,Gp,Gr,El,EF] (n (n (n (n z [CQ,FM,Gp,Gv,Ai,Co] z) [CQ,FM,Gp,Gv,BF,EW] z) [CQ,FM,Gp,Gv,BJ,CP] (n z [CQ,FM,Gp,Gv,Cp,EA] z)) [CQ,FM,Gp,GA,Ai,Co] (n (n (n z [CQ,FM,Gp,GA,Ai,Cx] z) [CQ,FM,Gp,GA,AA,Co] z) [CQ,FM,Gp,GA,AE,BF] (n z [CQ,FM,Gp,GA,Co,EV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababaab : t5ababaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababaa := (n t5ababaaa [CQ,FM,Gm,Ai,DB,El] t5ababaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababaa : t5ababaa.all (blocked 4 t4) = true := by
  simp only [t5ababaa, ReplayTree.all, n, ht5ababaaa, ht5ababaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abababa := (n (n (n (n (n z [CQ,FM,Gp,GA,Cp,EC] z) [CQ,FM,Gp,GA,Cp,EV] z) [CQ,FM,Gp,GA,CP,EF] (n (n z [CQ,FM,Gp,GA,Do,EA] z) [CQ,FM,Gp,GU,Ai,Co] z)) [CQ,FM,Gp,GU,Cp,EA] (n (n (n z [CQ,FM,Gp,Ag,BF,Cp] z) [CQ,FM,Gp,Ag,BJ,Cp] z) [CQ,FM,Gp,Ag,BJ,CI] (n z [CQ,FM,Gp,Ag,BJ,ET] z))) [CQ,FM,Gp,Ag,Cd,Cp] (n (n (n (n z [CQ,FM,Gp,Ag,Cp,CZ] z) [CQ,FM,Gp,Ag,Cp,DB] z) [CQ,FM,Gp,Ag,Cp,DK] (n (n z [CQ,FM,Gp,Ag,Cp,EE] z) [CQ,FM,Gp,Ag,Cp,EF] z)) [CQ,FM,Gp,Ah,Cp,EF] (n (n (n z [CQ,FM,Gp,Ai,AO,Co] z) [CQ,FM,Gp,Ai,Bo,Co] z) [CQ,FM,Gp,Ai,Bx,Co] (n z [CQ,FM,Gp,Ai,BF,Eh] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abababa : t5abababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abababb := (n (n (n (n (n z [CQ,FM,Gp,Ai,BJ,Ei] z) [CQ,FM,Gp,Ai,BJ,ET] z) [CQ,FM,Gp,Ai,Cd,Eh] (n (n z [CQ,FM,Gp,Ai,Co,Ek] z) [CQ,FM,Gp,Ai,Co,El] z)) [CQ,FM,Gp,Ai,Cp,DQ] (n (n (n z [CQ,FM,Gp,Ai,Ct,El] z) [CQ,FM,Gp,Ai,CZ,Eh] z) [CQ,FM,Gp,Ai,Dy,El] (n z [CQ,FM,Gp,Ai,DB,Eh] z))) [CQ,FM,Gp,Ai,DB,Ek] (n (n (n (n z [CQ,FM,Gp,Ai,DB,El] z) [CQ,FM,Gp,Ai,DK,Eh] z) [CQ,FM,Gp,Ai,DS,Eh] (n z [CQ,FM,Gp,Ai,Eh,EF] z)) [CQ,FM,Gp,Ai,El,FB] (n (n (n z [CQ,FM,Gp,Ap,BJ,Cp] z) [CQ,FM,Gp,AE,BJ,El] z) [CQ,FM,Gp,AO,Cp,EA] (n z [CQ,FM,Gp,Be,BJ,Eh] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abababb : t5abababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababab := (n t5abababa [CQ,FM,Gp,Ai,BJ,Eh] t5abababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababab : t5ababab.all (blocked 4 t4) = true := by
  simp only [t5ababab, ReplayTree.all, n, ht5abababa, ht5abababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababa := (n t5ababaa [CQ,FM,Gp,GA,Cp,EA] t5ababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababa : t5ababa.all (blocked 4 t4) = true := by
  simp only [t5ababa, ReplayTree.all, n, ht5ababaa, ht5ababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababbaa := (n (n (n (n (n z [CQ,FM,Gp,Bo,Cp,EA] z) [CQ,FM,Gp,Bo,Cp,EE] z) [CQ,FM,Gp,Bo,Cp,EF] (n (n z [CQ,FM,Gp,Bp,El,EF] z) [CQ,FM,Gp,Bx,Cp,EA] z)) [CQ,FM,Gp,Cp,DR,EA] (n (n (n z [CQ,FM,Gp,Cp,El,EA] z) [CQ,FM,Gp,Cp,EF,Fz] z) [CQ,FM,Gp,Dz,El,EF] (n z [CQ,FM,Gp,El,EF,EW] z))) [CQ,FM,Gq,GA,Cp,EF] (n (n (n (n z [CQ,FM,Gq,Ai,BJ,El] z) [CQ,FM,Gv,Ai,Cp,DG] z) [CQ,FM,GA,Ai,Co,DG] (n (n z [CQ,FM,GA,Ai,Cp,DE] z) [CQ,FM,GA,Ai,Cp,DG] z)) [CQ,FM,GA,Ai,CI,DE] (n (n (n z [CQ,FM,GA,Ai,CI,DG] z) [CQ,FM,GA,Ai,Do,DG] z) [CQ,FM,GA,Ai,DG,EW] (n z [CQ,FM,GA,AA,Cp,DG] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbaa : t5ababbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababbab := (n (n (n (n (n z [CQ,FM,GA,Cp,DG,EA] z) [CQ,FM,GM,Ai,Cp,Dy] z) [CQ,FM,GP,Ai,Cp,Dy] (n (n z [CQ,FM,GP,Bm,Cp,EF] z) [CQ,FM,GU,Ai,Co,Dy] z)) [CQ,FM,GU,Ai,Co,Dz] (n (n (n z [CQ,FM,GU,Ai,Cp,Dy] z) [CQ,FM,GU,Ai,Cp,DA] z) [CQ,FM,GU,Ai,Cp,DG] (n z [CQ,FM,GU,Ai,Ct,Dz] z))) [CQ,FM,GU,Ai,Cv,Dy] (n (n (n (n z [CQ,FM,GU,Ai,CI,Dy] z) [CQ,FM,GU,Ai,Do,Dy] z) [CQ,FM,GU,Ai,Dy,El] (n z [CQ,FM,GU,Ai,Dy,EW] z)) [CQ,FM,GU,AA,Cp,Dy] (n (n (n z [CQ,FM,GU,AE,BJ,Dz] z) [CQ,FM,GU,Bm,Cp,EF] z) [CQ,FM,GU,Cp,Dy,EA] (n z [CQ,FM,Ag,Bm,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbab : t5ababbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababba := (n t5ababbaa [CQ,FM,GA,Bp,Cd,CP] t5ababbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababba : t5ababba.all (blocked 4 t4) = true := by
  simp only [t5ababba, ReplayTree.all, n, ht5ababbaa, ht5ababbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababbba := (n (n (n (n (n z [CQ,FM,Ag,Bp,Cd,Cp] z) [CQ,FM,Ag,Bw,BJ,Cp] z) [CQ,FM,Ag,Bx,Cp,DB] (n (n z [CQ,FM,Ag,Bx,Cp,DK] z) [CQ,FM,Ah,Bp,Cd,Cp] z)) [CQ,FM,Ai,AO,Cp,DG] (n (n (n z [CQ,FM,Ai,AZ,Cp,Dy] z) [CQ,FM,Ai,Bm,BW,Cp] z) [CQ,FM,Ai,Bm,Ca,Cp] (n z [CQ,FM,Ai,Bm,Cd,Cp] z))) [CQ,FM,Ai,Bm,Cd,CI] (n (n (n (n z [CQ,FM,Ai,Bm,Cd,Eh] z) [CQ,FM,Ai,Bm,Cp,Dk] z) [CQ,FM,Ai,Bm,Cp,DK] (n (n z [CQ,FM,Ai,Bm,Cp,Ec] z) [CQ,FM,Ai,Bm,Cp,FJ] z)) [CQ,FM,Ai,Bn,Cd,Cp] (n (n (n z [CQ,FM,Ai,Bo,Co,DK] z) [CQ,FM,Ai,Bo,Cp,DG] z) [CQ,FM,Ai,Bo,Cp,DJ] (n z [CQ,FM,Ai,Bo,Cp,DK] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbba : t5ababbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababbbb := (n (n (n (n (n z [CQ,FM,Ai,Bt,BJ,Cp] z) [CQ,FM,Ai,Bu,Cp,DB] z) [CQ,FM,Ai,Bu,Cp,DJ] (n (n z [CQ,FM,Ai,Bw,BF,Cp] z) [CQ,FM,Ai,Bw,BJ,Cp] z)) [CQ,FM,Ai,Bw,BJ,CI] (n (n (n z [CQ,FM,Ai,Bw,BJ,Eh] z) [CQ,FM,Ai,Bw,Cd,Cp] z) [CQ,FM,Ai,Bw,Cp,CZ] (n z [CQ,FM,Ai,Bw,Cp,DB] z))) [CQ,FM,Ai,Bw,Cp,DK] (n (n (n (n z [CQ,FM,Ai,Bw,Cp,DS] z) [CQ,FM,Ai,Bw,Cp,Ec] z) [CQ,FM,Ai,Bw,Cp,EF] (n z [CQ,FM,Ai,Bw,Cp,FA] z)) [CQ,FM,Ai,Bw,Cp,FJ] (n (n (n z [CQ,FM,Ai,Bx,Co,DB] z) [CQ,FM,Ai,Bx,Co,DK] z) [CQ,FM,Ai,Bx,Cp,Dy] (n z [CQ,FM,Ai,Bx,Cp,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbbb : t5ababbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5ababbb := (n t5ababbba [CQ,FM,Ai,Bo,CI,DK] t5ababbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababbb : t5ababbb.all (blocked 4 t4) = true := by
  simp only [t5ababbb, ReplayTree.all, n, ht5ababbba, ht5ababbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ababb := (n t5ababba [CQ,FM,Ag,Bo,Cp,DK] t5ababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ababb : t5ababb.all (blocked 4 t4) = true := by
  simp only [t5ababb, ReplayTree.all, n, ht5ababba, ht5ababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abab := (n t5ababa [CQ,FM,Gp,Bm,Cp,EF] t5ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abab : t5abab.all (blocked 4 t4) = true := by
  simp only [t5abab, ReplayTree.all, n, ht5ababa, ht5ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5aba := (n t5abaa [CQ,FM,Gg,Cd,El,EA] t5abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5aba : t5aba.all (blocked 4 t4) = true := by
  simp only [t5aba, ReplayTree.all, n, ht5abaa, ht5abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbaaaa := (n (n (n (n (n z [CQ,FM,Ai,Bx,Cp,DK] z) [CQ,FM,Ai,Bx,Cp,FB] z) [CQ,FM,Ai,Bx,Cp,FK] (n (n z [CQ,FM,Ai,Bx,CI,DB] z) [CQ,FM,Ai,Bx,CI,DK] z)) [CQ,FM,Ai,Bx,DB,El] (n (n (n z [CQ,FM,Ai,BW,Dy,El] z) [CQ,FM,Ai,Cd,Dy,El] z) [CQ,FM,Ai,Cp,Dy,Ea] (n z [CQ,FM,Ai,Cp,Dy,FG] z))) [CQ,FM,Ai,Cp,DG,DR] (n (n (n (n z [CQ,FM,Ai,Cp,DG,Ea] z) [CQ,FM,Ai,Cp,DG,El] z) [CQ,FM,Ai,Cp,DG,Fy] (n (n z [CQ,FM,Ai,Cp,DG,FG] z) [CQ,FM,Ai,Cp,DK,Fz] z)) [CQ,FM,Ai,Cp,DK,FH] (n (n (n z [CQ,FM,Ai,Dy,DG,El] z) [CQ,FM,Ai,Dz,DK,El] z) [CQ,FM,Ak,Bm,Cd,Cp] (n z [CQ,FM,AA,Bm,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaaa : t5abbaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaaab := (n (n (n (n (n z [CQ,FM,AA,Bt,BJ,Cp] z) [CQ,FM,AA,Bw,BJ,Cp] z) [CQ,FM,AA,Bx,Cp,DB] (n (n z [CQ,FM,AA,Bx,Cp,DK] z) [CQ,FM,Be,Bm,Cd,Cp] z)) [CQ,FM,Be,Bw,BJ,Cp] (n (n (n z [CQ,FM,Bm,Bw,Cp,EF] z) [CQ,FM,Bm,Cd,Cp,EF] z) [CQ,FM,Bm,Cd,Cp,EW] (n z [CQ,FM,Bo,Cp,DK,EF] z))) [CQ,FM,Bp,Bx,Cp,EF] (n (n (n (n z [CQ,FM,Bw,BJ,Cp,EW] z) [CQ,FW,Gg,Gv,Cp,EF] z) [CQ,FW,Gg,GA,Ai,Co] (n z [CQ,FW,Gg,GA,Cp,EA] z)) [CQ,FW,Gg,GA,Cp,EF] (n (n (n z [CQ,FW,Gg,GA,Cp,EL] z) [CQ,FW,Gg,GA,Cy,EF] z) [CQ,FW,Gg,GA,El,EF] (n z [CQ,FW,Gg,GM,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaab : t5abbaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaaa := (n t5abbaaaa [CQ,FM,AA,Bo,Cp,DK] t5abbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaa : t5abbaaa.all (blocked 4 t4) = true := by
  simp only [t5abbaaa, ReplayTree.all, n, ht5abbaaaa, ht5abbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbaaba := (n (n (n (n (n z [CQ,FW,Gg,Ai,BF,El] z) [CQ,FW,Gg,Ai,BJ,Eh] z) [CQ,FW,Gg,Ai,BJ,El] (n (n z [CQ,FW,Gg,Ai,BJ,Et] z) [CQ,FW,Gg,Ai,Ca,El] z)) [CQ,FW,Gg,Ai,DB,El] (n (n (n z [CQ,FW,Gg,Ai,El,EF] z) [CQ,FW,Gg,Ar,BJ,El] z) [CQ,FW,Gg,Bo,Cp,EF] (n z [CQ,FW,Gg,BJ,El,EF] z))) [CQ,FW,Gg,Cp,El,EF] (n (n (n (n z [CQ,FW,Gg,El,EF] z) [CQ,FW,Gm,GA,Cp,EF] z) [CQ,FW,Gm,Ai,BJ,El] (n (n z [CQ,FW,GA,Ai,Cp,Dy] z) [CQ,FW,Ai,Bm,BJ,Cp] z)) [CQ,FW,Ai,Bo,Cp,DB] (n (n (n z [CQ,FX,Gb,Gg,El,EF] z) [CQ,FY,Gg,GA,Cp,EF] z) [CQ,FY,Gg,Ai,BJ,El] (n z [CQ,FZ,Gg,GA,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaaba : t5abbaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaabb := (n (n (n (n (n z [CQ,Gb,Gg,Gv,Cp,Fw] z) [CQ,Gb,Gg,GA,Cp,Fu] z) [CQ,Gb,Gg,GA,Dl,EF] (n (n z [CQ,Gb,Gg,GA,Do,EA] z) [CQ,Gb,Gg,Ag,Cp,CZ] z)) [CQ,Gb,Gg,Ai,AO,Co] (n (n (n z [CQ,Gb,Gg,Ai,BF,Fs] z) [CQ,Gb,Gg,Ai,BJ,Fq] z) [CQ,Gb,Gg,Ai,CT,El] (n z [CQ,Gb,Gg,Ai,CZ,Eh] z))) [CQ,Gb,Gg,AH,Cp,EF] (n (n (n (n z [CQ,Gb,Gg,AO,Cp,EA] z) [CQ,Gb,Gg,AO,El,EF] z) [CQ,Gb,Gg,Bb,BJ,El] (n z [CQ,Gb,Gg,Be,BJ,Eh] z)) [CQ,Gb,Gg,Be,El,EF] (n (n (n z [CQ,Gb,Gg,CZ,El,EF] z) [CQ,Gb,Gg,Do,El,EF] z) [CQ,Gb,Gg,El,EF,Fs] (n z [CQ,Gb,Gg,El,EF,Fw] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaabb : t5abbaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaab := (n t5abbaaba [CQ,FZ,Gg,Ai,BJ,El] t5abbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaab : t5abbaab.all (blocked 4 t4) = true := by
  simp only [t5abbaab, ReplayTree.all, n, ht5abbaaba, ht5abbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbaa := (n t5abbaaa [CQ,FW,Gg,Ag,BJ,Cp] t5abbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaa : t5abbaa.all (blocked 4 t4) = true := by
  simp only [t5abbaa, ReplayTree.all, n, ht5abbaaa, ht5abbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbabaa := (n (n (n (n (n z [CQ,Gb,Ai,AO,Cp,Dy] z) [CQ,Gb,Ai,Bm,Cp,CZ] z) [CQ,Gb,Be,Bm,BJ,Cp] (n (n z [CQ,Gc,Gg,GU,Ai,BF] z) [CQ,Gc,Gp,GA,Ai,BF] z)) [CQ,Gc,Gp,Ai,BJ,El] (n (n (n z [CQ,Gc,GU,Ai,BJ,Dz] z) [CQ,Ge,Gg,Gv,Cd,Cp] z) [CQ,Ge,Gp,Gv,BJ,Cp] (n z [CQ,Ge,Gp,GA,Cp,EF] z))) [CQ,Ge,GA,Bp,Cd,Cp] (n (n (n (n z [CQ,Gg,Gp,Ag,Cp,CZ] z) [CQ,Gg,Gp,Ai,AO,Co] z) [CQ,Gg,Gp,Ai,CZ,Eh] (n (n z [CQ,Gg,Gp,AO,Cp,EA] z) [CQ,Gg,Gp,AO,El,EF] z)) [CQ,Gg,Gp,CZ,El,EF] (n (n (n z [CQ,Gg,Gv,Ai,Cp,Dh] z) [CQ,Gg,Gv,Be,Cp,Dk] z) [CQ,Gg,Gv,Cp,Dk,Fw] (n z [CQ,Gg,GA,Ai,Cp,Dd] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabaa : t5abbabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbabab := (n (n (n (n (n z [CQ,Gg,GA,Ai,Cp,Dj] z) [CQ,Gg,GA,Ai,Cy,Dh] z) [CQ,Gg,GA,Ai,Cz,Dn] (n (n z [CQ,Gg,GA,Ai,CI,Dd] z) [CQ,Gg,GA,Ai,CI,Dh] z)) [CQ,Gg,GA,Ai,Dk,Dl] (n (n (n z [CQ,Gg,GA,Ar,Cp,Dh] z) [CQ,Gg,GA,Ar,Cy,CZ] z) [CQ,Gg,GA,AA,Cp,Dh] (n z [CQ,Gg,GA,AT,Cp,EF] z))) [CQ,Gg,GA,Bb,Cp,Dk] (n (n (n (n z [CQ,Gg,GA,Cp,Dh,EF] z) [CQ,Gg,GA,Cp,Dh,EL] z) [CQ,Gg,GI,Ai,Cp,CZ] (n z [CQ,Gg,GI,AA,Cp,CZ] z)) [CQ,Gg,GM,Ai,Cp,CV] (n (n (n z [CQ,Gg,GM,Ai,Cp,CZ] z) [CQ,Gg,GM,Ai,Cp,Dh] z) [CQ,Gg,GM,Ai,Cy,CZ] (n z [CQ,Gg,GM,Ai,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabab : t5abbabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbaba := (n t5abbabaa [CQ,Gg,GA,Ai,Cp,Dh] t5abbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbaba : t5abbaba.all (blocked 4 t4) = true := by
  simp only [t5abbaba, ReplayTree.all, n, ht5abbabaa, ht5abbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbabba := (n (n (n (n (n z [CQ,Gg,GM,AA,Cp,CZ] z) [CQ,Gg,GM,AO,Cp,EF] z) [CQ,Gg,GM,AT,Cp,EF] (n (n z [CQ,Gg,GM,Cp,CZ,EF] z) [CQ,Gg,GN,Ai,Cp,CZ] z)) [CQ,Gg,GP,Ai,Cp,CV] (n (n (n z [CQ,Gg,GP,Ai,Cp,CZ] z) [CQ,Gg,GP,Ai,Cp,Fh] z) [CQ,Gg,GP,Ai,CI,CZ] (n z [CQ,Gg,GP,Ai,CZ,Eh] z))) [CQ,Gg,GP,AA,Cp,CZ] (n (n (n (n z [CQ,Gg,GP,AL,Cp,EF] z) [CQ,Gg,GP,AO,Cp,EF] z) [CQ,Gg,GP,Be,Cp,CZ] (n (n z [CQ,Gg,GP,Cp,CZ,EW] z) [CQ,Gg,GQ,Ai,Cp,CZ] z)) [CQ,Gg,GR,Ai,Cp,CZ] (n (n (n z [CQ,Gg,GT,Ai,Cp,CZ] z) [CQ,Gg,GU,Ag,Cp,CZ] z) [CQ,Gg,GU,Ai,AO,Co] (n z [CQ,Gg,GU,Ai,Co,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabba : t5abbabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbabbb := (n (n (n (n (n z [CQ,Gg,GU,Ai,Cp,CV] z) [CQ,Gg,GU,Ai,Cp,CW] z) [CQ,Gg,GU,Ai,Cp,CX] (n (n z [CQ,Gg,GU,Ai,Cp,CY] z) [CQ,Gg,GU,Ai,Cp,CZ] z)) [CQ,Gg,GU,Ai,Cp,Da] (n (n (n z [CQ,Gg,GU,Ai,Cp,Dh] z) [CQ,Gg,GU,Ai,Cp,Dn] z) [CQ,Gg,GU,Ai,Cp,Dp] (n z [CQ,Gg,GU,Ai,Cp,Dw] z))) [CQ,Gg,GU,Ai,Cp,Fh] (n (n (n (n z [CQ,Gg,GU,Ai,Cq,CZ] z) [CQ,Gg,GU,Ai,Cs,CZ] z) [CQ,Gg,GU,Ai,Cw,CZ] (n z [CQ,Gg,GU,Ai,Cy,CZ] z)) [CQ,Gg,GU,Ai,CI,CV] (n (n (n z [CQ,Gg,GU,Ai,CI,CZ] z) [CQ,Gg,GU,Ai,CP,CZ] z) [CQ,Gg,GU,Ai,CV,EW] (n z [CQ,Gg,GU,Ai,CZ,Dl] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabbb : t5abbabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbabb := (n t5abbabba [CQ,Gg,GU,Ai,Co,Dn] t5abbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbabb : t5abbabb.all (blocked 4 t4) = true := by
  simp only [t5abbabb, ReplayTree.all, n, ht5abbabba, ht5abbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbab := (n t5abbaba [CQ,Gg,GM,Ar,Cp,CZ] t5abbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbab : t5abbab.all (blocked 4 t4) = true := by
  simp only [t5abbab, ReplayTree.all, n, ht5abbaba, ht5abbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abba := (n t5abbaa [CQ,Gb,GA,Ai,Do,Dy] t5abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abba : t5abba.all (blocked 4 t4) = true := by
  simp only [t5abba, ReplayTree.all, n, ht5abbaa, ht5abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbaaa := (n (n (n (n (n z [CQ,Gg,GU,Aj,Cp,CZ] z) [CQ,Gg,GU,Al,Cp,CZ] z) [CQ,Gg,GU,Ao,Cp,CZ] (n (n z [CQ,Gg,GU,Ar,Cp,CZ] z) [CQ,Gg,GU,AA,Cp,CV] z)) [CQ,Gg,GU,AA,Cp,CZ] (n (n (n z [CQ,Gg,GU,AA,CI,CZ] z) [CQ,Gg,GU,AE,Cp,CZ] z) [CQ,Gg,GU,AL,Cp,EF] (n z [CQ,Gg,GU,AO,Cp,EA] z))) [CQ,Gg,GU,AO,Cp,EF] (n (n (n (n z [CQ,Gg,GU,AO,El,EF] z) [CQ,Gg,GU,Bb,Cp,CZ] z) [CQ,Gg,GU,Cp,CV,EA] (n (n z [CQ,Gg,GU,Cp,CZ,EA] z) [CQ,Gg,GU,CZ,El,EF] z)) [CQ,Gg,GV,Ai,Cp,CZ] (n (n (n z [CQ,Gg,GY,Ai,Cp,CZ] z) [CQ,Gg,Hb,Ai,Cp,CZ] z) [CQ,Gg,Af,Ai,Cp,CZ] (n z [CQ,Gg,Ag,As,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaaa : t5abbbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbaab := (n (n (n (n (n z [CQ,Gg,Ag,Bc,Cd,Cp] z) [CQ,Gg,Ag,Bx,Cp,CZ] z) [CQ,Gg,Ag,Cd,Cp,CZ] (n (n z [CQ,Gg,Ag,Cp,CZ,Dk] z) [CQ,Gg,Ai,As,Cp,CZ] z)) [CQ,Gg,Ai,At,Cp,CZ] (n (n (n z [CQ,Gg,Ai,AH,Cp,Dk] z) [CQ,Gg,Ai,AK,Cd,Cp] z) [CQ,Gg,Ai,AL,BW,Cp] (n z [CQ,Gg,Ai,AL,Ca,Cp] z))) [CQ,Gg,Ai,AL,Cd,Cp] (n (n (n (n z [CQ,Gg,Ai,AL,Cd,CI] z) [CQ,Gg,Ai,AL,Cd,Eh] z) [CQ,Gg,Ai,AL,Cp,Dk] (n z [CQ,Gg,Ai,AL,Cp,DK] z)) [CQ,Gg,Ai,AL,Cp,Ec] (n (n (n z [CQ,Gg,Ai,AL,Cp,Fo] z) [CQ,Gg,Ai,AM,Cd,Cp] z) [CQ,Gg,Ai,AN,Cd,Cp] (n z [CQ,Gg,Ai,AO,AZ,Co] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaab : t5abbbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbaa := (n t5abbbaaa [CQ,Gg,Ag,AO,Cd,Cp] t5abbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaa : t5abbbaa.all (blocked 4 t4) = true := by
  simp only [t5abbbaa, ReplayTree.all, n, ht5abbbaaa, ht5abbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbaba := (n (n (n (n (n z [CQ,Gg,Ai,AO,BR,CI] z) [CQ,Gg,Ai,AO,BW,Cp] z) [CQ,Gg,Ai,AO,BW,CI] (n (n z [CQ,Gg,Ai,AO,BW,Do] z) [CQ,Gg,Ai,AO,BW,EW] z)) [CQ,Gg,Ai,AO,BY,Cp] (n (n (n z [CQ,Gg,Ai,AO,BZ,Cp] z) [CQ,Gg,Ai,AO,Ca,Cp] z) [CQ,Gg,Ai,AO,Ca,Cy] (n z [CQ,Gg,Ai,AO,Ca,CI] z))) [CQ,Gg,Ai,AO,Ca,El] (n (n (n (n z [CQ,Gg,Ai,AO,Cb,Cp] z) [CQ,Gg,Ai,AO,Cc,Cp] z) [CQ,Gg,Ai,AO,Cd,Co] (n (n z [CQ,Gg,Ai,AO,Cd,Cp] z) [CQ,Gg,Ai,AO,Cd,Cq] z)) [CQ,Gg,Ai,AO,Cd,Cr] (n (n (n z [CQ,Gg,Ai,AO,Cd,Cw] z) [CQ,Gg,Ai,AO,Cd,Cy] z) [CQ,Gg,Ai,AO,Cd,CI] (n z [CQ,Gg,Ai,AO,Cd,CP] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbaba : t5abbbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbabb := (n (n (n (n (n z [CQ,Gg,Ai,AO,Cd,Eh] z) [CQ,Gg,Ai,AO,Ce,Cp] z) [CQ,Gg,Ai,AO,Ck,Cp] (n (n z [CQ,Gg,Ai,AO,Cm,Cp] z) [CQ,Gg,Ai,AO,Co,Cz] z)) [CQ,Gg,Ai,AO,Co,DK] (n (n (n z [CQ,Gg,Ai,AO,Cp,Cz] z) [CQ,Gg,Ai,AO,Cp,CC] z) [CQ,Gg,Ai,AO,Cp,CO] (n z [CQ,Gg,Ai,AO,Cp,Dc] z))) [CQ,Gg,Ai,AO,Cp,Dg] (n (n (n (n z [CQ,Gg,Ai,AO,Cp,Dh] z) [CQ,Gg,Ai,AO,Cp,Dk] z) [CQ,Gg,Ai,AO,Cp,DG] (n z [CQ,Gg,Ai,AO,Cp,DJ] z)) [CQ,Gg,Ai,AO,Cp,DK] (n (n (n z [CQ,Gg,Ai,AO,Cp,DP] z) [CQ,Gg,Ai,AO,Cp,Ec] z) [CQ,Gg,Ai,AO,CI,Dk] (n z [CQ,Gg,Ai,AO,CI,DK] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbabb : t5abbbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbab := (n t5abbbaba [CQ,Gg,Ai,AO,Cd,Dl] t5abbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbab : t5abbbab.all (blocked 4 t4) = true := by
  simp only [t5abbbab, ReplayTree.all, n, ht5abbbaba, ht5abbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbba := (n t5abbbaa [CQ,Gg,Ai,AO,BR,Cp] t5abbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbba : t5abbba.all (blocked 4 t4) = true := by
  simp only [t5abbba, ReplayTree.all, n, ht5abbbaa, ht5abbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbbaa := (n (n (n (n (n z [CQ,Gg,Ai,AQ,Cp,CZ] z) [CQ,Gg,Ai,AR,BJ,Cp] z) [CQ,Gg,Ai,AT,BF,Cp] (n (n z [CQ,Gg,Ai,AT,BJ,Cp] z) [CQ,Gg,Ai,AT,BJ,Cy] z)) [CQ,Gg,Ai,AT,BJ,CI] (n (n (n z [CQ,Gg,Ai,AT,BJ,El] z) [CQ,Gg,Ai,AT,BJ,Et] z) [CQ,Gg,Ai,AT,Ca,Cp] (n z [CQ,Gg,Ai,AT,Cd,Cp] z))) [CQ,Gg,Ai,AT,Cp,CZ] (n (n (n (n z [CQ,Gg,Ai,AT,Cp,Dh] z) [CQ,Gg,Ai,AT,Cp,DB] z) [CQ,Gg,Ai,AT,Cp,EF] (n (n z [CQ,Gg,Ai,AX,Cp,CZ] z) [CQ,Gg,Ai,AX,Cp,Fh] z)) [CQ,Gg,Ai,AY,BJ,Cp] (n (n (n z [CQ,Gg,Ai,AZ,BF,Do] z) [CQ,Gg,Ai,AZ,BF,Fs] z) [CQ,Gg,Ai,AZ,BJ,Dl] (n z [CQ,Gg,Ai,AZ,Cp,CT] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbaa : t5abbbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbbab := (n (n (n (n (n z [CQ,Gg,Ai,AZ,Cp,CZ] z) [CQ,Gg,Ai,AZ,Cp,Fw] z) [CQ,Gg,Ai,AZ,CI,CZ] (n (n z [CQ,Gg,Ai,Ba,Cd,Cp] z) [CQ,Gg,Ai,Bc,Cd,Cp] z)) [CQ,Gg,Ai,Bd,Cd,Cp] (n (n (n z [CQ,Gg,Ai,Bo,Cp,Dh] z) [CQ,Gg,Ai,Bu,Cp,CZ] z) [CQ,Gg,Ai,Bw,Cp,CZ] (n z [CQ,Gg,Ai,Bx,Cp,CV] z))) [CQ,Gg,Ai,Bx,Cp,CZ] (n (n (n (n z [CQ,Gg,Ai,Bx,CI,CZ] z) [CQ,Gg,Ai,BE,Cp,CZ] z) [CQ,Gg,Ai,BJ,Dh,El] (n z [CQ,Gg,Ai,BW,Cp,Fg] z)) [CQ,Gg,Ai,BW,CV,El] (n (n (n z [CQ,Gg,Ai,BW,CZ,El] z) [CQ,Gg,Ai,Ca,CZ,El] z) [CQ,Gg,Ai,Ca,Dh,El] (n z [CQ,Gg,Ai,Cd,Cp,Fg] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbab : t5abbbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbba := (n t5abbbbaa [CQ,Gg,Ai,AZ,Cp,CV] t5abbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbba : t5abbbba.all (blocked 4 t4) = true := by
  simp only [t5abbbba, ReplayTree.all, n, ht5abbbbaa, ht5abbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbbba := (n (n (n (n (n z [CQ,Gg,Ai,Cd,CZ,Eh] z) [CQ,Gg,Ai,Cd,CZ,El] z) [CQ,Gg,Ai,Cp,CV,Ea] (n (n z [CQ,Gg,Ai,Cp,CV,Fm] z) [CQ,Gg,Ai,Cp,CZ,Ea] z)) [CQ,Gg,Ai,Cp,Dg,Fg] (n (n (n z [CQ,Gg,Ai,Cp,Dh,El] z) [CQ,Gg,Ai,Cp,Dk,Fs] z) [CQ,Gg,Ai,CZ,Dk,Eh] (n z [CQ,Gg,Ai,CZ,DK,El] z))) [CQ,Gg,Aj,AO,Cd,Cp] (n (n (n (n z [CQ,Gg,Am,AO,Cd,Cp] z) [CQ,Gg,Ao,AO,Cd,Cp] z) [CQ,Gg,Ar,AO,BJ,Cy] (n (n z [CQ,Gg,Ar,AO,Ca,Cp] z) [CQ,Gg,Ar,AO,Cd,Cp] z)) [CQ,Gg,Ar,AT,BJ,Cp] (n (n (n z [CQ,Gg,As,Bc,BJ,Cp] z) [CQ,Gg,AA,AL,Cd,Cp] z) [CQ,Gg,AA,AO,BW,Cp] (n z [CQ,Gg,AA,AO,Ca,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbba : t5abbbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbbbb := (n (n (n (n (n z [CQ,Gg,AA,AO,Cd,CI] z) [CQ,Gg,AA,AO,Cp,Dk] z) [CQ,Gg,AA,AO,Cp,DK] (n (n z [CQ,Gg,AA,AR,BJ,Cp] z) [CQ,Gg,AA,AT,BJ,Cp] z)) [CQ,Gg,AA,AZ,Cp,CZ] (n (n (n z [CQ,Gg,AA,Bx,Cp,CZ] z) [CQ,Gg,AE,AO,Cd,Cp] z) [CQ,Gg,AL,Cd,Cp,EW] (n z [CQ,Gg,AO,AZ,Cp,EA] z))) [CQ,Gg,AO,AZ,El,EF] (n (n (n (n z [CQ,Gg,AO,Bb,Cd,Cp] z) [CQ,Gg,AO,Bx,Cp,EF] z) [CQ,Gg,AO,BW,Cp,EA] (n z [CQ,Gg,AO,Cd,Cp,EA] z)) [CQ,Gg,AO,Cd,El,EF] (n (n (n z [CQ,Gg,AZ,Bb,BJ,Cp] z) [CQ,Gg,Cd,CZ,El,EF] z) [CQ,Gg,CZ,Dk,El,EF] (n z [CQ,Gh,GU,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbbb : t5abbbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5abbbbb := (n t5abbbbba [CQ,Gg,AA,AO,Cd,Cp] t5abbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbbb : t5abbbbb.all (blocked 4 t4) = true := by
  simp only [t5abbbbb, ReplayTree.all, n, ht5abbbbba, ht5abbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbbb := (n t5abbbba [CQ,Gg,Ai,Cd,CV,El] t5abbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbbb : t5abbbb.all (blocked 4 t4) = true := by
  simp only [t5abbbb, ReplayTree.all, n, ht5abbbba, ht5abbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abbb := (n t5abbba [CQ,Gg,Ai,AP,Cd,Cp] t5abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abbb : t5abbb.all (blocked 4 t4) = true := by
  simp only [t5abbb, ReplayTree.all, n, ht5abbba, ht5abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5abb := (n t5abba [CQ,Gg,GU,Ai,CZ,Eh] t5abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5abb : t5abb.all (blocked 4 t4) = true := by
  simp only [t5abb, ReplayTree.all, n, ht5abba, ht5abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ab := (n t5aba [CQ,FM,Ai,Bx,Cp,DG] t5abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ab : t5ab.all (blocked 4 t4) = true := by
  simp only [t5ab, ReplayTree.all, n, ht5aba, ht5abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5a := (n t5aa [Cu,Gg,AA,AO,BJ,Cp] t5ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5a : t5a.all (blocked 4 t4) = true := by
  simp only [t5a, ReplayTree.all, n, ht5aa, ht5ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaaaaa := (n (n (n (n (n z [CQ,Gj,GU,Ai,Cp,CZ] z) [CQ,Gj,Ai,AO,Cd,Cp] z) [CQ,Gk,GA,Ai,Cd,Dl] (n (n z [CQ,Gk,GA,Bb,Cd,Cp] z) [CQ,Gk,GU,Ai,BJ,Dl] z)) [CQ,Gk,GU,Bb,BJ,Cp] (n (n (n z [CQ,Gm,Gv,Ai,Cp,CZ] z) [CQ,Gm,GA,Ai,Cp,CV] z) [CQ,Gm,GA,Ai,Cp,CZ] (n z [CQ,Gm,GA,Ai,Cp,Dh] z))) [CQ,Gm,GA,Ai,Cy,CZ] (n (n (n (n z [CQ,Gm,GA,Ai,CI,CZ] z) [CQ,Gm,GA,Ar,Cp,CZ] z) [CQ,Gm,GA,AA,Cp,CZ] (n (n z [CQ,Gm,GA,AO,Cp,EF] z) [CQ,Gm,GA,Cp,CZ,EF] z)) [CQ,Gm,GM,Ai,Cp,CZ] (n (n (n z [CQ,Gm,GU,Ai,Cp,CZ] z) [CQ,Gm,Ai,AL,BJ,Cp] z) [CQ,Gm,Ai,AO,BF,Cp] (n z [CQ,Gm,Ai,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaaa : t5baaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaaab := (n (n (n (n (n z [CQ,Gm,Ai,AO,BJ,CI] z) [CQ,Gm,Ai,AO,BJ,El] z) [CQ,Gm,Ai,AO,Ca,Cp] (n (n z [CQ,Gm,Ai,AO,Cd,Cp] z) [CQ,Gm,Ai,AO,Cp,CZ] z)) [CQ,Gm,Ai,AO,Cp,DB] (n (n (n z [CQ,Gm,Ai,AO,Cp,DJ] z) [CQ,Gm,Ai,AO,Cp,EF] z) [CQ,Gm,Ai,AT,BJ,Cp] (n z [CQ,Gm,Ai,Bo,Cp,CZ] z))) [CQ,Gm,Ai,Bu,Cp,CZ] (n (n (n (n z [CQ,Gm,Ai,BJ,CZ,El] z) [CQ,Gm,Ai,Cp,CZ,El] z) [CQ,Gm,Ar,AO,BJ,Cp] (n z [CQ,Gm,AA,AO,BJ,Cp] z)) [CQ,Gn,GA,Ai,Cp,CZ] (n (n (n z [CQ,Go,Ai,AO,BJ,Cp] z) [CQ,Gp,Gv,Ai,Cp,CV] z) [CQ,Gp,Gv,Be,Cp,CZ] (n z [CQ,Gp,GA,Ai,Co,Dn] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaab : t5baaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaaa := (n t5baaaaaa [CQ,Gm,Ai,AO,BJ,Cy] t5baaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaa : t5baaaaa.all (blocked 4 t4) = true := by
  simp only [t5baaaaa, ReplayTree.all, n, ht5baaaaaa, ht5baaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaaaba := (n (n (n (n (n z [CQ,Gp,GA,Ai,Cp,CW] z) [CQ,Gp,GA,Ai,Cp,Dn] z) [CQ,Gp,GA,Ai,CI,CV] (n (n z [CQ,Gp,GA,Ai,CV,EW] z) [CQ,Gp,GA,Ai,CZ,Dl] z)) [CQ,Gp,GA,AA,Cp,CV] (n (n (n z [CQ,Gp,GA,Bb,Cp,CZ] z) [CQ,Gp,GA,Cp,CV,EA] z) [CQ,Gp,GU,Ai,Cp,CV] (n z [CQ,Gp,Ag,Bc,BJ,Cp] z))) [CQ,Gp,Ag,Bo,Cp,CZ] (n (n (n (n z [CQ,Gp,Ai,AH,Cp,CZ] z) [CQ,Gp,Ai,AL,BF,Cp] z) [CQ,Gp,Ai,AL,BJ,Cp] (n (n z [CQ,Gp,Ai,AL,BJ,CI] z) [CQ,Gp,Ai,AL,BJ,Eh] z)) [CQ,Gp,Ai,AL,Cd,Cp] (n (n (n z [CQ,Gp,Ai,AL,Cp,CZ] z) [CQ,Gp,Ai,AL,Cp,DB] z) [CQ,Gp,Ai,AL,Cp,DK] (n z [CQ,Gp,Ai,AL,Cp,DS] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaaba : t5baaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaabb := (n (n (n (n (n z [CQ,Gp,Ai,AL,Cp,Fh] z) [CQ,Gp,Ai,AM,BJ,Cp] z) [CQ,Gp,Ai,AO,BF,Do] (n (n z [CQ,Gp,Ai,AO,BJ,Dl] z) [CQ,Gp,Ai,AO,Co,DB] z)) [CQ,Gp,Ai,AO,Cp,CT] (n (n (n z [CQ,Gp,Ai,AO,Cp,CV] z) [CQ,Gp,Ai,AO,Cp,CZ] z) [CQ,Gp,Ai,AO,Cp,Dy] (n z [CQ,Gp,Ai,AO,Cp,DB] z))) [CQ,Gp,Ai,AO,Cp,DD] (n (n (n (n z [CQ,Gp,Ai,AO,Cp,Fw] z) [CQ,Gp,Ai,AO,Cp,FB] z) [CQ,Gp,Ai,AO,CI,CZ] (n z [CQ,Gp,Ai,AO,CI,DB] z)) [CQ,Gp,Ai,AO,DB,El] (n (n (n z [CQ,Gp,Ai,Bc,BJ,Cp] z) [CQ,Gp,Ai,Bm,Cp,CZ] z) [CQ,Gp,Ai,Bo,Cp,CV] (n z [CQ,Gp,Ai,Bo,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaabb : t5baaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaab := (n t5baaaaba [CQ,Gp,Ai,AL,Cp,EF] t5baaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaab : t5baaaab.all (blocked 4 t4) = true := by
  simp only [t5baaaab, ReplayTree.all, n, ht5baaaaba, ht5baaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaaa := (n t5baaaaa [CQ,Gp,GA,Ai,Cp,CV] t5baaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaa : t5baaaa.all (blocked 4 t4) = true := by
  simp only [t5baaaa, ReplayTree.all, n, ht5baaaaa, ht5baaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaabaa := (n (n (n (n (n z [CQ,Gp,Ai,Bs,Cp,CZ] z) [CQ,Gp,Ai,Bx,Cp,CV] z) [CQ,Gp,Ai,Cp,CV,DR] (n (n z [CQ,Gp,Ai,Cp,CV,El] z) [CQ,Gp,Ai,Cp,CV,Fg] z)) [CQ,Gp,Ai,Cp,CZ,Fs] (n (n (n z [CQ,Gp,Ai,Cp,CZ,Fz] z) [CQ,Gp,Ai,CZ,Dz,El] z) [CQ,Gp,AA,AL,BJ,Cp] (n z [CQ,Gp,AA,AO,Cp,CZ] z))) [CQ,Gp,AA,AO,Cp,DB] (n (n (n (n z [CQ,Gp,AA,Bo,Cp,CZ] z) [CQ,Gp,AL,BJ,Cp,EW] z) [CQ,Gp,AO,Bb,BJ,Cp] (n (n z [CQ,Gp,AO,Bp,Cp,EF] z) [CQ,Gp,Bo,Cp,CZ,EF] z)) [CQ,Gq,GA,Ai,Cp,CZ] (n (n (n z [CQ,Gq,Ai,AO,BJ,Cp] z) [CQ,Gr,Ai,AO,Cp,DK] z) [CQ,Gr,Ai,Bx,Cp,CZ] (n z [CQ,Gu,GA,Ai,BJ,Dl] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabaa : t5baaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaabab := (n (n (n (n (n z [CQ,GA,Ai,Cp,CV,DG] z) [CQ,GP,Ai,Bm,Cp,CZ] z) [CQ,GU,Ai,AO,Cp,Dy] (n (n z [CQ,GU,Ai,Bm,Cp,CZ] z) [CQ,GU,Ai,Cp,CV,Dy] z)) [CQ,GU,Ai,Cp,CZ,Dy] (n (n (n z [CQ,Ai,AL,Bm,Cd,Cp] z) [CQ,Ai,AL,Bw,BJ,Cp] z) [CQ,Ai,AO,AZ,Cp,Dy] (n z [CQ,Ai,AO,Bm,Cd,Cp] z))) [CQ,Ai,AO,Bx,Cp,DB] (n (n (n (n z [CQ,Ai,AO,BW,Cp,Dy] z) [CQ,Ai,AO,Cd,Cp,Dy] z) [CQ,Ai,AO,Cp,Dy,DG] (n z [CQ,Ai,AO,Cp,Dz,DK] z)) [CQ,Ai,Bm,Bw,Cp,CZ] (n (n (n z [CQ,Ai,Bm,Cd,Cp,CZ] z) [CQ,Ai,Bm,Cp,CZ,Dk] z) [CQ,Ai,Bo,Cp,CZ,DK] (n z [CQ,Ai,Bp,Bx,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabab : t5baaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaaba := (n t5baaabaa [CQ,Gu,GA,Bb,BJ,Cp] t5baaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaaba : t5baaaba.all (blocked 4 t4) = true := by
  simp only [t5baaaba, ReplayTree.all, n, ht5baaabaa, ht5baaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaabba := (n (n (n (n (n z [Dx,FX,Gg,Ai,BJ,El] z) [Dx,Gg,GA,Ai,CI,CZ] z) [Dx,Gg,GA,AA,Cp,CZ] (n (n z [Dx,Gg,Ai,AO,BJ,CI] z) [Dx,Gg,AA,AO,BJ,Cp] z)) [DI,FW,Gg,GA,Cp,EF] (n (n (n z [DI,FW,Gg,Ai,BJ,El] z) [DI,Gg,GU,Ai,CI,CZ] z) [DI,Gg,GU,AA,Cp,CZ] (n z [DI,Gg,Ai,AO,Cd,CI] z))) [DI,Gg,AA,AO,Cd,Cp] (n (n (n (n z [DT,FM,Gg,GU,AA,BF] z) [DT,FM,Gp,GA,AA,BF] z) [Ee,Gg,GA,Ai,CI,CZ] (n (n z [Eq,Gg,GA,Ai,CI,CZ] z) [Eq,Gg,AA,AO,BJ,Cp] z)) [EB,FM,Gg,GU,Ai,BF] (n (n (n z [EB,FM,Gp,GA,Ai,BF] z) [EB,FM,Gp,Ai,BJ,El] z) [EB,Gg,GU,Ai,Cp,CZ] (n z [EB,Gg,Ai,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabba : t5baaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaabbb := (n (n (n (n (n z [EM,FM,Gp,Gv,BJ,CI] z) [EX,Gg,AA,AO,BJ,Cp] z) [Fi,Gg,GA,Ai,CI,CZ] (n (n z [Fi,Gg,AA,AO,BJ,Cp] z) [Ft,FM,Gg,Gv,Cd,Cp] z)) [Ft,FM,Gp,Gv,BJ,Cp] (n (n (n z [Ft,FM,Gp,GA,Cp,EF] z) [Ft,Gg,GU,Ai,Cp,CZ] z) [Ft,Gg,Ai,AO,Cd,Cp] (n z [FE,Gg,GA,Ai,CI,Dk] z))) [FE,Gg,AA,AZ,BJ,Cp] (n (n (n (n z [FE,Gk,GA,Ai,Cd,CI] z) [FE,Gk,GU,AA,BJ,Cp] z) [FE,Gp,GA,Ai,CI,CZ] (n z [FE,Gp,AA,AO,BJ,Cp] z)) [FE,Gu,GA,Ai,BJ,CI] (n (n (n z [FE,Gu,GA,AA,BJ,Cp] z) [FL,Gg,GA,Ai,Cd,CI] z) [FL,Gg,GU,AA,BJ,Cp] (n z [FL,Gp,GA,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabbb : t5baaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baaabb := (n t5baaabba [EM,FM,Gg,Gv,Cd,CI] t5baaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaabb : t5baaabb.all (blocked 4 t4) = true := by
  simp only [t5baaabb, ReplayTree.all, n, ht5baaabba, ht5baaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaab := (n t5baaaba [Dx,FX,Gg,GA,Cp,EF] t5baaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaab : t5baaab.all (blocked 4 t4) = true := by
  simp only [t5baaab, ReplayTree.all, n, ht5baaaba, ht5baaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaa := (n t5baaaa [CQ,Gp,Ai,Bo,CI,CZ] t5baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaa : t5baaa.all (blocked 4 t4) = true := by
  simp only [t5baaa, ReplayTree.all, n, ht5baaaa, ht5baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabaaa := (n (n (n (n (n z [FM,Gb,Gg,GA,AA,Co] z) [FM,Gb,Gg,GA,CH,EF] z) [FM,Gb,Gg,Ag,BJ,CI] (n (n z [FM,Gb,Gg,Az,BJ,El] z) [FM,Gb,Gg,AA,El,EF] z)) [FM,Gb,Gg,CI,El,EF] (n (n (n z [FM,Gb,GA,Ai,CI,Dy] z) [FM,Gb,GA,AA,Cp,Dy] z) [FM,Gb,Ai,Bm,BJ,CI] (n z [FM,Gb,Ai,Bo,CI,DB] z))) [FM,Gb,AA,Bm,BJ,Cp] (n (n (n (n z [FM,Gb,AA,Bo,Cp,DB] z) [FM,Gg,Gp,GA,AA,Co] z) [FM,Gg,Gp,Ag,BJ,CI] (n (n z [FM,Gg,Gp,AA,El,EF] z) [FM,Gg,Gp,CI,El,EF] z)) [FM,Gg,Gr,GM,Cp,EF] (n (n (n z [FM,Gg,Gr,Ai,Ca,El] z) [FM,Gg,Gv,Ai,BR,CI] z) [FM,Gg,Gv,Ai,BW,CI] (n z [FM,Gg,Gv,Ai,Ca,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabaaa : t5baabaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabaab := (n (n (n (n (n z [FM,Gg,Gv,Ai,Cd,Ew] z) [FM,Gg,Gv,Ai,CI,Dk] z) [FM,Gg,Gv,Ai,CI,DK] (n (n z [FM,Gg,Gv,Ai,CI,Ec] z) [FM,Gg,Gv,Ak,Cd,CI] z)) [FM,Gg,Gv,AA,BW,Cp] (n (n (n z [FM,Gg,Gv,AA,Cd,CI] z) [FM,Gg,Gv,Be,Cd,CI] z) [FM,Gg,Gv,Cd,CI,EF] (n z [FM,Gg,Gv,Cd,CI,EW] z))) [FM,Gg,Gv,Cd,CI,Fe] (n (n (n (n z [FM,Gg,Gx,Ai,Cd,CI] z) [FM,Gg,Gy,Ai,Cd,CI] z) [FM,Gg,Gz,Ai,Cd,CI] (n z [FM,Gg,GA,GU,AA,Co] z)) [FM,Gg,GA,Ag,Cd,CI] (n (n (n z [FM,Gg,GA,Ai,BR,CI] z) [FM,Gg,GA,Ai,BR,Fe] z) [FM,Gg,GA,Ai,BS,CI] (n z [FM,Gg,GA,Ai,BT,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabaab : t5baabaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabaa := (n t5baabaaa [FM,Gg,Gv,Ai,Cd,CI] t5baabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabaa : t5baabaa.all (blocked 4 t4) = true := by
  simp only [t5baabaa, ReplayTree.all, n, ht5baabaaa, ht5baabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baababa := (n (n (n (n (n z [FM,Gg,GA,Ai,BV,CI] z) [FM,Gg,GA,Ai,BW,CI] z) [FM,Gg,GA,Ai,BW,Fe] (n (n z [FM,Gg,GA,Ai,BY,CI] z) [FM,Gg,GA,Ai,BZ,CI] z)) [FM,Gg,GA,Ai,Ca,CI] (n (n (n z [FM,Gg,GA,Ai,Cb,CI] z) [FM,Gg,GA,Ai,Cc,CI] z) [FM,Gg,GA,Ai,Cd,CG] (n z [FM,Gg,GA,Ai,Cd,CH] z))) [FM,Gg,GA,Ai,Cd,CI] (n (n (n (n z [FM,Gg,GA,Ai,Cd,CS] z) [FM,Gg,GA,Ai,Cd,Dr] z) [FM,Gg,GA,Ai,Cd,Ew] (n (n z [FM,Gg,GA,Ai,Ce,CI] z) [FM,Gg,GA,Ai,Cf,Cp] z)) [FM,Gg,GA,Ai,Cf,CI] (n (n (n z [FM,Gg,GA,Ai,Ch,CI] z) [FM,Gg,GA,Ai,Ck,CH] z) [FM,Gg,GA,Ai,Ck,CI] (n z [FM,Gg,GA,Ai,Cm,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baababa : t5baababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baababb := (n (n (n (n (n z [FM,Gg,GA,Ai,Cz,CG] z) [FM,Gg,GA,Ai,Cz,CI] z) [FM,Gg,GA,Ai,CB,CI] (n (n z [FM,Gg,GA,Ai,CC,CI] z) [FM,Gg,GA,Ai,CG,DK] z)) [FM,Gg,GA,Ai,CH,Dk] (n (n (n z [FM,Gg,GA,Ai,CI,CO] z) [FM,Gg,GA,Ai,CI,Dc] z) [FM,Gg,GA,Ai,CI,Dd] (n z [FM,Gg,GA,Ai,CI,Dg] z))) [FM,Gg,GA,Ai,CI,Dh] (n (n (n (n z [FM,Gg,GA,Ai,CI,Dk] z) [FM,Gg,GA,Ai,CI,DE] z) [FM,Gg,GA,Ai,CI,DG] (n z [FM,Gg,GA,Ai,CI,DJ] z)) [FM,Gg,GA,Ai,CI,DK] (n (n (n z [FM,Gg,GA,Ai,CI,DP] z) [FM,Gg,GA,Ai,CI,Ec] z) [FM,Gg,GA,Aj,Cd,CI] (n z [FM,Gg,GA,Al,Cd,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baababb : t5baababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabab := (n t5baababa [FM,Gg,GA,Ai,Cx,CI] t5baababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabab : t5baabab.all (blocked 4 t4) = true := by
  simp only [t5baabab, ReplayTree.all, n, ht5baababa, ht5baababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baaba := (n t5baabaa [FM,Gg,GA,Ai,BU,CI] t5baabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baaba : t5baaba.all (blocked 4 t4) = true := by
  simp only [t5baaba, ReplayTree.all, n, ht5baabaa, ht5baabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabbaa := (n (n (n (n (n z [FM,Gg,GA,Ao,Cd,CI] z) [FM,Gg,GA,Ar,Ca,CI] z) [FM,Gg,GA,Ar,Cd,CI] (n (n z [FM,Gg,GA,Ax,Cd,Cp] z) [FM,Gg,GA,Az,BJ,CH] z)) [FM,Gg,GA,AA,BR,Cp] (n (n (n z [FM,Gg,GA,AA,BR,CI] z) [FM,Gg,GA,AA,BW,Cp] z) [FM,Gg,GA,AA,BW,CI] (n z [FM,Gg,GA,AA,BW,Do] z))) [FM,Gg,GA,AA,BW,EW] (n (n (n (n z [FM,Gg,GA,AA,BW,Fe] z) [FM,Gg,GA,AA,BZ,Cp] z) [FM,Gg,GA,AA,Ca,Cy] (n (n z [FM,Gg,GA,AA,Ca,CI] z) [FM,Gg,GA,AA,Cd,Cy] z)) [FM,Gg,GA,AA,Cd,CI] (n (n (n z [FM,Gg,GA,AA,Co,Cz] z) [FM,Gg,GA,AA,Cp,Cz] z) [FM,Gg,GA,AA,Cp,Dg] (n z [FM,Gg,GA,AA,Cp,DG] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbaa : t5baabbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabbab := (n (n (n (n (n z [FM,Gg,GA,AA,CI,DK] z) [FM,Gg,GA,AE,Cd,CI] z) [FM,Gg,GA,Bb,Cd,CI] (n (n z [FM,Gg,GA,BR,CI,EF] z) [FM,Gg,GA,BR,CI,EK] z)) [FM,Gg,GA,BW,Cp,EP] (n (n (n z [FM,Gg,GA,BW,CI,EA] z) [FM,Gg,GA,BW,CI,EF] z) [FM,Gg,GA,Ca,CI,EF] (n z [FM,Gg,GA,Ca,CI,EL] z))) [FM,Gg,GA,Cd,CI,EA] (n (n (n (n z [FM,Gg,GA,Cd,CI,EF] z) [FM,Gg,GA,Cd,CI,EK] z) [FM,Gg,GA,Cd,CI,ER] (n z [FM,Gg,GA,CI,Dk,EF] z)) [FM,Gg,GA,CI,DK,EF] (n (n (n z [FM,Gg,GB,Ai,Cd,CI] z) [FM,Gg,GC,Ai,Cd,CI] z) [FM,Gg,GD,Ai,Cd,CI] (n z [FM,Gg,GE,Ai,Cd,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbab : t5baabbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabba := (n t5baabbaa [FM,Gg,GA,AA,CI,Dk] t5baabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabba : t5baabba.all (blocked 4 t4) = true := by
  simp only [t5baabba, ReplayTree.all, n, ht5baabbaa, ht5baabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabbba := (n (n (n (n (n z [FM,Gg,GI,Ai,BJ,CI] z) [FM,Gg,GI,AA,BF,Cp] z) [FM,Gg,GI,AA,BJ,Cp] (n (n z [FM,Gg,GI,AA,BJ,CI] z) [FM,Gg,GI,AA,BJ,El] z)) [FM,Gg,GI,AA,BJ,Es] (n (n (n z [FM,Gg,GI,AA,Cd,Cp] z) [FM,Gg,GI,AA,Cp,CZ] z) [FM,Gg,GI,AA,Cp,DB] (n z [FM,Gg,GI,AA,Cp,Eb] z))) [FM,Gg,GI,AA,Cp,EF] (n (n (n (n z [FM,Gg,GI,BJ,Cp,Fe] z) [FM,Gg,GJ,AA,BJ,Cp] z) [FM,Gg,GK,AA,BJ,Cp] (n (n z [FM,Gg,replayWordGL,AA,BJ,Cp] z) [FM,Gg,GM,Ai,Ca,CI] z)) [FM,Gg,GM,Ai,Cd,CI] (n (n (n z [FM,Gg,GM,Ar,BJ,CI] z) [FM,Gg,GM,AA,BF,Cp] z) [FM,Gg,GM,AA,BJ,Cp] (n z [FM,Gg,GM,AA,BJ,Cy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbba : t5baabbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabbbb := (n (n (n (n (n z [FM,Gg,GM,AA,BJ,El] z) [FM,Gg,GM,AA,BJ,Et] z) [FM,Gg,GM,AA,Ca,Cp] (n (n z [FM,Gg,GM,AA,Cd,Cp] z) [FM,Gg,GM,AA,Cp,CZ] z)) [FM,Gg,GM,AA,Cp,DB] (n (n (n z [FM,Gg,GM,AA,Cp,EF] z) [FM,Gg,GN,AA,BJ,Cp] z) [FM,Gg,GO,AA,BJ,Cp] (n z [FM,Gg,GP,GX,Cp,EF] z))) [FM,Gg,GP,Ai,BF,CI] (n (n (n (n z [FM,Gg,GP,Ai,BJ,CI] z) [FM,Gg,GP,Ai,BJ,Ew] z) [FM,Gg,GP,Ai,Cd,CI] (n z [FM,Gg,GP,Ai,CI,CZ] z)) [FM,Gg,GP,Ai,CI,DB] (n (n (n z [FM,Gg,GP,Ai,CI,DS] z) [FM,Gg,GP,Ai,CI,Ec] z) [FM,Gg,GP,AA,BF,Cp] (n z [FM,Gg,GP,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbbb : t5baabbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5baabbb := (n t5baabbba [FM,Gg,GM,AA,BJ,CI] t5baabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabbb : t5baabbb.all (blocked 4 t4) = true := by
  simp only [t5baabbb, ReplayTree.all, n, ht5baabbba, ht5baabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baabb := (n t5baabba [FM,Gg,GG,Ai,Cd,CI] t5baabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baabb : t5baabb.all (blocked 4 t4) = true := by
  simp only [t5baabb, ReplayTree.all, n, ht5baabba, ht5baabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baab := (n t5baaba [FM,Gg,GA,Am,Cd,CI] t5baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baab : t5baab.all (blocked 4 t4) = true := by
  simp only [t5baab, ReplayTree.all, n, ht5baaba, ht5baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baa := (n t5baaa [FL,Gp,GA,AA,BJ,Cp] t5baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baa : t5baa.all (blocked 4 t4) = true := by
  simp only [t5baa, ReplayTree.all, n, ht5baaa, ht5baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babaaaa := (n (n (n (n (n z [FM,Gg,GP,AA,BJ,Eh] z) [FM,Gg,GP,AA,BJ,El] z) [FM,Gg,GP,AA,Cd,Cp] (n (n z [FM,Gg,GP,AA,Cp,CZ] z) [FM,Gg,GP,AA,Cp,DB] z)) [FM,Gg,GP,AA,Cp,DS] (n (n (n z [FM,Gg,GP,AA,Cp,Ec] z) [FM,Gg,GP,AA,Cp,EF] z) [FM,Gg,GP,Be,BJ,CI] (n z [FM,Gg,GP,BJ,Cp,Fe] z))) [FM,Gg,GP,BJ,CI,EW] (n (n (n (n z [FM,Gg,GP,BJ,CI,Fe] z) [FM,Gg,GQ,AA,BJ,Cp] z) [FM,Gg,GR,Ai,BJ,CI] (n (n z [FM,Gg,GR,AA,BJ,Cp] z) [FM,Gg,GT,AA,BJ,Cp] z)) [FM,Gg,GU,GX,Cp,EF] (n (n (n z [FM,Gg,GU,Ai,AA,Co] z) [FM,Gg,GU,Ai,BJ,CG] z) [FM,Gg,GU,Ai,BR,CI] (n z [FM,Gg,GU,Ai,BW,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaaa : t5babaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaaab := (n (n (n (n (n z [FM,Gg,GU,Ai,Cd,CI] z) [FM,Gg,GU,Ai,Co,CG] z) [FM,Gg,GU,Ai,CG,DB] (n (n z [FM,Gg,GU,Ai,CI,Dk] z) [FM,Gg,GU,Ai,CI,DK] z)) [FM,Gg,GU,Ar,BJ,CI] (n (n (n z [FM,Gg,GU,Ax,BJ,Cp] z) [FM,Gg,GU,Az,BJ,Cp] z) [FM,Gg,GU,AA,BF,Cp] (n z [FM,Gg,GU,AA,BF,Cv] z))) [FM,Gg,GU,AA,BF,CI] (n (n (n (n z [FM,Gg,GU,AA,BF,Do] z) [FM,Gg,GU,AA,BF,El] z) [FM,Gg,GU,AA,BF,EW] (n z [FM,Gg,GU,AA,BF,Fe] z)) [FM,Gg,GU,AA,BG,Cp] (n (n (n z [FM,Gg,GU,AA,BH,Cp] z) [FM,Gg,GU,AA,BI,Cp] z) [FM,Gg,GU,AA,BJ,Co] (n z [FM,Gg,GU,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaab : t5babaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaaa := (n t5babaaaa [FM,Gg,GU,Ai,Ca,CI] t5babaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaa : t5babaaa.all (blocked 4 t4) = true := by
  simp only [t5babaaa, ReplayTree.all, n, ht5babaaaa, ht5babaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babaaba := (n (n (n (n (n z [FM,Gg,GU,AA,BJ,Cr] z) [FM,Gg,GU,AA,BJ,Cs] z) [FM,Gg,GU,AA,BJ,Cw] (n (n z [FM,Gg,GU,AA,BJ,Cy] z) [FM,Gg,GU,AA,BJ,CI] z)) [FM,Gg,GU,AA,BJ,CP] (n (n (n z [FM,Gg,GU,AA,BJ,Dl] z) [FM,Gg,GU,AA,BJ,Eh] z) [FM,Gg,GU,AA,BJ,El] (n z [FM,Gg,GU,AA,BJ,Es] z))) [FM,Gg,GU,AA,BJ,Ey] (n (n (n (n z [FM,Gg,GU,AA,BK,Cp] z) [FM,Gg,GU,AA,BL,Cp] z) [FM,Gg,GU,AA,BN,Cp] (n (n z [FM,Gg,GU,AA,BO,Cp] z) [FM,Gg,GU,AA,BQ,Cp] z)) [FM,Gg,GU,AA,BW,Cp] (n (n (n z [FM,Gg,GU,AA,Ca,Cp] z) [FM,Gg,GU,AA,Cd,Cp] z) [FM,Gg,GU,AA,Cd,CI] (n z [FM,Gg,GU,AA,Co] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaaba : t5babaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaabb := (n (n (n (n (n z [FM,Gg,GU,AA,Co,DB] z) [FM,Gg,GU,AA,Cp,Ct] z) [FM,Gg,GU,AA,Cp,CM] (n (n z [FM,Gg,GU,AA,Cp,CT] z) [FM,Gg,GU,AA,Cp,CV] z)) [FM,Gg,GU,AA,Cp,CZ] (n (n (n z [FM,Gg,GU,AA,Cp,Dk] z) [FM,Gg,GU,AA,Cp,Dy] z) [FM,Gg,GU,AA,Cp,DB] (n z [FM,Gg,GU,AA,Cp,DD] z))) [FM,Gg,GU,AA,Cp,DK] (n (n (n (n z [FM,Gg,GU,AA,Cp,DS] z) [FM,Gg,GU,AA,Cp,Eb] z) [FM,Gg,GU,AA,Cp,EA] (n z [FM,Gg,GU,AA,Cp,EF] z)) [FM,Gg,GU,AA,Cp,EO] (n (n (n z [FM,Gg,GU,AA,Cp,Fw] z) [FM,Gg,GU,AA,Cp,FB] z) [FM,Gg,GU,AA,CI,CZ] (n z [FM,Gg,GU,AA,CI,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaabb : t5babaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5babaab := (n t5babaaba [FM,Gg,GU,AA,Co,Cp] t5babaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaab : t5babaab.all (blocked 4 t4) = true := by
  simp only [t5babaab, ReplayTree.all, n, ht5babaaba, ht5babaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babaa := (n t5babaaa [FM,Gg,GU,AA,BJ,Cq] t5babaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babaa : t5babaa.all (blocked 4 t4) = true := by
  simp only [t5babaa, ReplayTree.all, n, ht5babaaa, ht5babaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bababaa := (n (n (n (n (n z [FM,Gg,GU,AA,El,EF] z) [FM,Gg,GU,AG,BJ,Cp] z) [FM,Gg,GU,Bh,BJ,Cp] (n (n z [FM,Gg,GU,BF,Cp,EP] z) [FM,Gg,GU,BJ,Cp,EP] z)) [FM,Gg,GU,Cg,Cp,EA] (n (n (n z [FM,Gg,GU,Cp,EA,EP] z) [FM,Gg,GV,AA,BJ,Cp] z) [FM,Gg,GW,Ai,BJ,Cp] (n z [FM,Gg,GW,AA,BJ,Cp] z))) [FM,Gg,GX,Ai,Cd,Eh] (n (n (n (n z [FM,Gg,GX,Ai,Cp,Ec] z) [FM,Gg,GY,Ai,Ck,Cp] z) [FM,Gg,GY,Az,BJ,Cp] (n (n z [FM,Gg,GY,AA,BJ,Cp] z) [FM,Gg,Ha,AA,BJ,Cp] z)) [FM,Gg,Hb,AA,BJ,Cp] (n (n (n z [FM,Gg,Ad,Ai,Cd,CI] z) [FM,Gg,Af,AA,BJ,Cp] z) [FM,Gg,Ag,Ai,Cd,CI] (n z [FM,Gg,Ag,As,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababaa : t5bababaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababab := (n (n (n (n (n z [FM,Gg,Ag,Bo,Cd,CI] z) [FM,Gg,Ag,BJ,Cd,CI] z) [FM,Gg,Ag,Cd,Cp,CI] (n (n z [FM,Gg,Ag,Cd,CI] z) [FM,Gg,Ah,Ai,Cd,CI] z)) [FM,Gg,Ai,As,BJ,CI] (n (n (n z [FM,Gg,Ai,AH,Cd,CI] z) [FM,Gg,Ai,AL,Cd,CI] z) [FM,Gg,Ai,AO,BR,CI] (n z [FM,Gg,Ai,AO,BW,CI] z))) [FM,Gg,Ai,AO,Ca,CI] (n (n (n (n z [FM,Gg,Ai,AO,Cd,CI] z) [FM,Gg,Ai,AO,CI,Dk] z) [FM,Gg,Ai,AO,CI,DK] (n z [FM,Gg,Ai,AX,BJ,CI] z)) [FM,Gg,Ai,AZ,Cd,CI] (n (n (n z [FM,Gg,Ai,AZ,CI,Dk] z) [FM,Gg,Ai,Bm,Cd,CI] z) [FM,Gg,Ai,Bo,BR,CI] (n z [FM,Gg,Ai,Bo,BW,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababab : t5bababab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababa := (n t5bababaa [FM,Gg,Ag,Ax,Cd,Cp] t5bababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababa : t5bababa.all (blocked 4 t4) = true := by
  simp only [t5bababa, ReplayTree.all, n, ht5bababaa, ht5bababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bababba := (n (n (n (n (n z [FM,Gg,Ai,Bo,Cd,CI] z) [FM,Gg,Ai,Bo,CI,Dk] z) [FM,Gg,Ai,Bo,CI,DK] (n (n z [FM,Gg,Ai,Bs,Cd,CI] z) [FM,Gg,Ai,Bw,BJ,CI] z)) [FM,Gg,Ai,Bx,Cd,CI] (n (n (n z [FM,Gg,Ai,Bx,CI,DK] z) [FM,Gg,Ai,BR,CI,DY] z) [FM,Gg,Ai,BR,CI,El] (n z [FM,Gg,Ai,BW,Cg,El] z))) [FM,Gg,Ai,BW,CI,DR] (n (n (n (n z [FM,Gg,Ai,BW,CI,Ea] z) [FM,Gg,Ai,BW,CI,El] z) [FM,Gg,Ai,Ca,CI,El] (n (n z [FM,Gg,Ai,Cd,Cg,El] z) [FM,Gg,Ai,Cd,CI,DR] z)) [FM,Gg,Ai,Cd,CI,DY] (n (n (n z [FM,Gg,Ai,Cd,CI,Eh] z) [FM,Gg,Ai,Cd,CI,El] z) [FM,Gg,Ai,Cd,CI,Ev] (n z [FM,Gg,Ai,Cd,CI,Fs] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababba : t5bababba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababbb := (n (n (n (n (n z [FM,Gg,Ai,Cd,Eh,Ew] z) [FM,Gg,Ai,Cg,Cp,Ea] z) [FM,Gg,Ai,CI,Dk,El] (n (n z [FM,Gg,Ai,CI,DK,El] z) [FM,Gg,Ap,AA,BJ,Cp] z)) [FM,Gg,Aq,AA,BJ,Cp] (n (n (n z [FM,Gg,As,Ax,BJ,Cp] z) [FM,Gg,As,AA,BJ,Cp] z) [FM,Gg,At,AA,BJ,Cp] (n z [FM,Gg,Ax,Bo,Cd,Cp] z))) [FM,Gg,Ax,Bx,BJ,Cp] (n (n (n (n z [FM,Gg,Az,AZ,BJ,Cp] z) [FM,Gg,AA,AO,BW,Cp] z) [FM,Gg,AA,AO,Cd,CI] (n z [FM,Gg,AA,AQ,BJ,Cp] z)) [FM,Gg,AA,AR,BJ,Cp] (n (n (n z [FM,Gg,AA,AT,BJ,Cp] z) [FM,Gg,AA,AX,BJ,Cp] z) [FM,Gg,AA,AZ,BF,Cp] (n z [FM,Gg,AA,AZ,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababbb : t5bababbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bababb := (n t5bababba [FM,Gg,Ai,Cd,CI,Fz] t5bababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bababb : t5bababb.all (blocked 4 t4) = true := by
  simp only [t5bababb, ReplayTree.all, n, ht5bababba, ht5bababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babab := (n t5bababa [FM,Gg,Ai,Bo,Ca,CI] t5bababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babab : t5babab.all (blocked 4 t4) = true := by
  simp only [t5babab, ReplayTree.all, n, ht5bababa, ht5bababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5baba := (n t5babaa [FM,Gg,GU,AA,DB,El] t5babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5baba : t5baba.all (blocked 4 t4) = true := by
  simp only [t5baba, ReplayTree.all, n, ht5babaa, ht5babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbaaa := (n (n (n (n (n z [FM,Gg,AA,AZ,BJ,El] z) [FM,Gg,AA,AZ,Cd,Cp] z) [FM,Gg,AA,AZ,Cp,CZ] (n (n z [FM,Gg,AA,AZ,Cp,Dk] z) [FM,Gg,AA,AZ,Cp,DB] z)) [FM,Gg,AA,AZ,Cp,EF] (n (n (n z [FM,Gg,AA,Bo,BW,Cp] z) [FM,Gg,AA,Bo,Cd,CI] z) [FM,Gg,AA,Bt,BJ,Cp] (n z [FM,Gg,AA,Bu,BJ,Cp] z))) [FM,Gg,AA,Bw,BJ,Cp] (n (n (n (n z [FM,Gg,AA,Bx,BF,Cp] z) [FM,Gg,AA,Bx,BJ,Cp] z) [FM,Gg,AA,Bx,BJ,CI] (n (n z [FM,Gg,AA,Bx,BJ,El] z) [FM,Gg,AA,Bx,Cd,Cp] z)) [FM,Gg,AA,Bx,Cp,CZ] (n (n (n z [FM,Gg,AA,Bx,Cp,DB] z) [FM,Gg,AA,Bx,Cp,DK] z) [FM,Gg,AA,Bx,Cp,EF] (n z [FM,Gg,AA,BE,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaaa : t5babbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbaab := (n (n (n (n (n z [FM,Gg,AA,BJ,Cp,Ea] z) [FM,Gg,AA,BW,Cp,DR] z) [FM,Gg,AA,BW,Cp,Ea] (n (n z [FM,Gg,Bo,Cd,CI,EF] z) [FM,Gg,Cd,CI,El,EF] z)) [FM,Gh,GA,Ai,Cd,CI] (n (n (n z [FM,Gh,GU,AA,BJ,Cp] z) [FM,Gi,GA,Ai,Cd,CI] z) [FM,Gi,GU,AA,BJ,Cp] (n z [FM,Gj,GA,Ai,Cd,CI] z))) [FM,Gj,GU,AA,BJ,Cp] (n (n (n (n z [FM,Gm,Gv,Ai,BJ,CI] z) [FM,Gm,Gv,AA,BJ,Cp] z) [FM,Gm,GA,Ai,BF,CI] (n z [FM,Gm,GA,Ai,BJ,CI] z)) [FM,Gm,GA,Ai,Ca,CI] (n (n (n z [FM,Gm,GA,Ai,Cd,CI] z) [FM,Gm,GA,Ai,CI,CZ] z) [FM,Gm,GA,Ai,CI,DB] (n z [FM,Gm,GA,Ai,CI,DJ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaab : t5babbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbaa := (n t5babbaaa [FM,Gg,AA,BF,Cp,Ea] t5babbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaa : t5babbaa.all (blocked 4 t4) = true := by
  simp only [t5babbaa, ReplayTree.all, n, ht5babbaaa, ht5babbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbaba := (n (n (n (n (n z [FM,Gm,GA,AA,BF,Cp] z) [FM,Gm,GA,AA,BJ,Cp] z) [FM,Gm,GA,AA,BJ,Cy] (n (n z [FM,Gm,GA,AA,BJ,CI] z) [FM,Gm,GA,AA,BJ,El] z)) [FM,Gm,GA,AA,Ca,Cp] (n (n (n z [FM,Gm,GA,AA,Cd,Cp] z) [FM,Gm,GA,AA,Cp,CZ] z) [FM,Gm,GA,AA,Cp,DB] (n z [FM,Gm,GA,AA,Cp,DJ] z))) [FM,Gm,GA,AA,Cp,EF] (n (n (n (n z [FM,Gm,GA,BJ,CI,EF] z) [FM,Gm,GA,Cp,CI,EF] z) [FM,Gm,GM,Ai,BJ,CI] (n (n z [FM,Gm,GM,AA,BJ,Cp] z) [FM,Gm,GU,Ai,BJ,CI] z)) [FM,Gm,GU,AA,BJ,Cp] (n (n (n z [FM,Gm,Ai,AA,BJ,El] z) [FM,Gm,Ai,AO,BJ,CI] z) [FM,Gm,Ai,Bo,BJ,CI] (n z [FM,Gm,Ai,Bu,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbaba : t5babbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbabb := (n (n (n (n (n z [FM,Gm,AA,AO,BJ,Cp] z) [FM,Gm,AA,Bo,BJ,Cp] z) [FM,Gm,AA,Bu,BJ,Cp] (n (n z [FM,Gn,GA,Ai,BJ,CI] z) [FM,Gn,GA,AA,BJ,Cp] z)) [FM,Go,GA,Ai,BJ,CI] (n (n (n z [FM,Go,GA,AA,BJ,Cp] z) [FM,Gp,Gv,Ai,BF,CI] z) [FM,Gp,Gv,Ai,BJ,CI] (n z [FM,Gp,Gv,Ai,BJ,Ew] z))) [FM,Gp,Gv,Ai,Cd,CI] (n (n (n (n z [FM,Gp,Gv,Ai,CI,CZ] z) [FM,Gp,Gv,Ai,CI,DB] z) [FM,Gp,Gv,Ai,CI,DK] (n z [FM,Gp,Gv,Ai,CI,DS] z)) [FM,Gp,Gv,AA,BF,Cp] (n (n (n z [FM,Gp,Gv,AA,BJ,Cp] z) [FM,Gp,Gv,AA,BJ,CI] z) [FM,Gp,Gv,AA,BJ,Eh] (n z [FM,Gp,Gv,AA,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbabb : t5babbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbab := (n t5babbaba [FM,Gm,Ai,BJ,CI,El] t5babbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbab : t5babbab.all (blocked 4 t4) = true := by
  simp only [t5babbab, ReplayTree.all, n, ht5babbaba, ht5babbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babba := (n t5babbaa [FM,Gm,GA,Ar,BJ,CI] t5babbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babba : t5babba.all (blocked 4 t4) = true := by
  simp only [t5babba, ReplayTree.all, n, ht5babbaa, ht5babbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbbaa := (n (n (n (n (n z [FM,Gp,Gv,AA,Cp,DB] z) [FM,Gp,Gv,AA,Cp,DK] z) [FM,Gp,Gv,AA,Cp,DS] (n (n z [FM,Gp,Gv,AA,Cp,EF] z) [FM,Gp,Gv,Be,BJ,CI] z)) [FM,Gp,Gv,BJ,Cp,Fe] (n (n (n z [FM,Gp,Gv,BJ,CI,EW] z) [FM,Gp,Gv,BJ,CI,Fe] z) [FM,Gp,Gx,Ai,BJ,CI] (n z [FM,Gp,Gx,AA,BJ,Cp] z))) [FM,Gp,Gy,Ai,BJ,CI] (n (n (n (n z [FM,Gp,Gy,AA,BJ,Cp] z) [FM,Gp,Gz,Ai,BJ,CI] z) [FM,Gp,Gz,AA,BJ,Cp] (n (n z [FM,Gp,GA,Ag,BJ,CI] z) [FM,Gp,GA,Ai,AA,Co] z)) [FM,Gp,GA,Ai,BF,CI] (n (n (n z [FM,Gp,GA,Ai,BF,Fe] z) [FM,Gp,GA,Ai,BG,CI] z) [FM,Gp,GA,Ai,BH,CI] (n z [FM,Gp,GA,Ai,BI,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbaa : t5babbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbbab := (n (n (n (n (n z [FM,Gp,GA,Ai,BJ,CH] z) [FM,Gp,GA,Ai,BJ,CI] z) [FM,Gp,GA,Ai,BJ,CS] (n (n z [FM,Gp,GA,Ai,BJ,Dr] z) [FM,Gp,GA,Ai,BJ,Ew] z)) [FM,Gp,GA,Ai,BL,CI] (n (n (n z [FM,Gp,GA,Ai,BN,CI] z) [FM,Gp,GA,Ai,BO,CI] z) [FM,Gp,GA,Ai,BP,CI] (n z [FM,Gp,GA,Ai,BQ,CI] z))) [FM,Gp,GA,Ai,BR,CI] (n (n (n (n z [FM,Gp,GA,Ai,BW,CI] z) [FM,Gp,GA,Ai,Ca,CI] z) [FM,Gp,GA,Ai,Cd,CI] (n z [FM,Gp,GA,Ai,Co,CG] z)) [FM,Gp,GA,Ai,Co,CI] (n (n (n z [FM,Gp,GA,Ai,Ct,CI] z) [FM,Gp,GA,Ai,Cx,CI] z) [FM,Gp,GA,Ai,CB,CI] (n z [FM,Gp,GA,Ai,CG,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbab : t5babbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbba := (n t5babbbaa [FM,Gp,GA,Ai,BJ,CG] t5babbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbba : t5babbba.all (blocked 4 t4) = true := by
  simp only [t5babbba, ReplayTree.all, n, ht5babbbaa, ht5babbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbbba := (n (n (n (n (n z [FM,Gp,GA,Ai,CI,CM] z) [FM,Gp,GA,Ai,CI,CT] z) [FM,Gp,GA,Ai,CI,CV] (n (n z [FM,Gp,GA,Ai,CI,CZ] z) [FM,Gp,GA,Ai,CI,Dk] z)) [FM,Gp,GA,Ai,CI,Dy] (n (n (n z [FM,Gp,GA,Ai,CI,DB] z) [FM,Gp,GA,Ai,CI,DD] z) [FM,Gp,GA,Ai,CI,DG] (n z [FM,Gp,GA,Ai,CI,DK] z))) [FM,Gp,GA,Ai,CI,DP] (n (n (n (n z [FM,Gp,GA,Ai,CI,DS] z) [FM,Gp,GA,Aj,BJ,CI] z) [FM,Gp,GA,Al,BJ,CI] (n (n z [FM,Gp,GA,Ao,BJ,CI] z) [FM,Gp,GA,Ar,BJ,CI] z)) [FM,Gp,GA,Ax,BJ,Cp] (n (n (n z [FM,Gp,GA,Az,BJ,Cp] z) [FM,Gp,GA,AA,BF,Cp] z) [FM,Gp,GA,AA,BF,CI] (n z [FM,Gp,GA,AA,BF,Do] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbba : t5babbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbbbb := (n (n (n (n (n z [FM,Gp,GA,AA,BF,Fe] z) [FM,Gp,GA,AA,BG,Cp] z) [FM,Gp,GA,AA,BH,Cp] (n (n z [FM,Gp,GA,AA,BI,Cp] z) [FM,Gp,GA,AA,BJ,Co] z)) [FM,Gp,GA,AA,BJ,Cp] (n (n (n z [FM,Gp,GA,AA,BJ,Cq] z) [FM,Gp,GA,AA,BJ,Cr] z) [FM,Gp,GA,AA,BJ,Cw] (n z [FM,Gp,GA,AA,BJ,Cy] z))) [FM,Gp,GA,AA,BJ,CI] (n (n (n (n z [FM,Gp,GA,AA,BJ,CP] z) [FM,Gp,GA,AA,BJ,CR] z) [FM,Gp,GA,AA,BJ,Dl] (n z [FM,Gp,GA,AA,BJ,Eh] z)) [FM,Gp,GA,AA,BK,Cp] (n (n (n z [FM,Gp,GA,AA,BL,Cp] z) [FM,Gp,GA,AA,BN,Cp] z) [FM,Gp,GA,AA,BO,Cp] (n z [FM,Gp,GA,AA,BQ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbbb : t5babbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5babbbb := (n t5babbbba [FM,Gp,GA,AA,BF,EW] t5babbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbbb : t5babbbb.all (blocked 4 t4) = true := by
  simp only [t5babbbb, ReplayTree.all, n, ht5babbbba, ht5babbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babbb := (n t5babbba [FM,Gp,GA,Ai,CG,DK] t5babbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babbb : t5babbb.all (blocked 4 t4) = true := by
  simp only [t5babbb, ReplayTree.all, n, ht5babbba, ht5babbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5babb := (n t5babba [FM,Gp,Gv,AA,Cp,CZ] t5babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5babb : t5babb.all (blocked 4 t4) = true := by
  simp only [t5babb, ReplayTree.all, n, ht5babba, ht5babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bab := (n t5baba [FM,Gg,AA,AZ,BJ,CI] t5babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bab : t5bab.all (blocked 4 t4) = true := by
  simp only [t5bab, ReplayTree.all, n, ht5baba, ht5babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5ba := (n t5baa [FM,Gg,GP,AA,BJ,CI] t5bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5ba : t5ba.all (blocked 4 t4) = true := by
  simp only [t5ba, ReplayTree.all, n, ht5baa, ht5bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaaaaa := (n (n (n (n (n z [FM,Gp,GA,AA,Ca,Cp] z) [FM,Gp,GA,AA,Cd,Cp] z) [FM,Gp,GA,AA,Cd,CI] (n (n z [FM,Gp,GA,AA,Co] z) [FM,Gp,GA,AA,Co,Cp] z)) [FM,Gp,GA,AA,Co,DB] (n (n (n z [FM,Gp,GA,AA,Co,DK] z) [FM,Gp,GA,AA,Cp,Ct] z) [FM,Gp,GA,AA,Cp,CM] (n z [FM,Gp,GA,AA,Cp,CN] z))) [FM,Gp,GA,AA,Cp,CT] (n (n (n (n z [FM,Gp,GA,AA,Cp,CV] z) [FM,Gp,GA,AA,Cp,CZ] z) [FM,Gp,GA,AA,Cp,Dk] (n (n z [FM,Gp,GA,AA,Cp,Dy] z) [FM,Gp,GA,AA,Cp,DB] z)) [FM,Gp,GA,AA,Cp,DD] (n (n (n z [FM,Gp,GA,AA,Cp,DG] z) [FM,Gp,GA,AA,Cp,DK] z) [FM,Gp,GA,AA,Cp,DP] (n z [FM,Gp,GA,AA,Cp,DS] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaaa : t5bbaaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaaab := (n (n (n (n (n z [FM,Gp,GA,AA,Cp,EF] z) [FM,Gp,GA,AA,Cp,EO] z) [FM,Gp,GA,AA,Cp,Fw] (n (n z [FM,Gp,GA,AA,Cp,FB] z) [FM,Gp,GA,AA,Cp,FK] z)) [FM,Gp,GA,AA,CI,CZ] (n (n (n z [FM,Gp,GA,AA,CI,DB] z) [FM,Gp,GA,AA,CI,DK] z) [FM,Gp,GA,AA,DB,El] (n z [FM,Gp,GA,AE,BJ,CI] z))) [FM,Gp,GA,AF,BJ,CI] (n (n (n (n z [FM,Gp,GA,AG,BJ,Cp] z) [FM,Gp,GA,Bb,BJ,CI] z) [FM,Gp,GA,Bh,BJ,Cp] (n z [FM,Gp,GA,BF,Cp,EP] z)) [FM,Gp,GA,BF,CI,EA] (n (n (n z [FM,Gp,GA,BJ,Cp,EP] z) [FM,Gp,GA,BJ,CI,EA] z) [FM,Gp,GA,Cg,Cp,EA] (n z [FM,Gp,GA,Cp,CI,EA] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaab : t5bbaaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaaa := (n t5bbaaaaa [FM,Gp,GA,AA,Cp,EA] t5bbaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaa : t5bbaaaa.all (blocked 4 t4) = true := by
  simp only [t5bbaaaa, ReplayTree.all, n, ht5bbaaaaa, ht5bbaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaaaba := (n (n (n (n (n z [FM,Gp,GA,Cp,EF,Fe] z) [FM,Gp,GA,CI,Dz,EF] z) [FM,Gp,GB,Ai,BJ,CI] (n (n z [FM,Gp,GC,Ai,BJ,CI] z) [FM,Gp,GC,AA,BJ,Cp] z)) [FM,Gp,GD,Ai,BJ,CI] (n (n (n z [FM,Gp,GD,AA,BJ,Cp] z) [FM,Gp,GE,Ai,BJ,CI] z) [FM,Gp,GE,AA,BJ,Cp] (n z [FM,Gp,GF,AA,BJ,Cp] z))) [FM,Gp,GG,Ai,BJ,CI] (n (n (n (n z [FM,Gp,GG,AA,BJ,Cp] z) [FM,Gp,GI,AA,BJ,Cp] z) [FM,Gp,GM,Ai,BJ,CI] (n (n z [FM,Gp,GM,AA,BJ,Cp] z) [FM,Gp,GP,Ai,BJ,CI] z)) [FM,Gp,GP,AA,BJ,Cp] (n (n (n z [FM,Gp,GU,Ai,BF,CI] z) [FM,Gp,GU,Ai,BJ,CI] z) [FM,Gp,GU,Ai,Cd,CI] (n z [FM,Gp,GU,Ai,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaaba : t5bbaaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaabb := (n (n (n (n (n z [FM,Gp,GU,Ai,CI,DK] z) [FM,Gp,GU,AA,BF,Cp] z) [FM,Gp,GU,AA,BJ,Cp] (n (n z [FM,Gp,GU,AA,BJ,CI] z) [FM,Gp,GU,AA,Cd,Cp] z)) [FM,Gp,GU,AA,Cp,CZ] (n (n (n z [FM,Gp,GU,AA,Cp,DB] z) [FM,Gp,GU,AA,Cp,DK] z) [FM,Gp,GU,AA,Cp,EF] (n z [FM,Gp,GX,Ai,BJ,Eh] z))) [FM,Gp,GX,Ai,Cp,DS] (n (n (n (n z [FM,Gp,Ad,Ai,BJ,CI] z) [FM,Gp,Ad,AA,BJ,Cp] z) [FM,Gp,Ae,Ai,BJ,CI] (n z [FM,Gp,Ag,Ai,BJ,CI] z)) [FM,Gp,Ag,Ax,BJ,Cp] (n (n (n z [FM,Gp,Ag,AA,BJ,Cp] z) [FM,Gp,Ag,Bo,BJ,CI] z) [FM,Gp,Ag,Bx,BJ,CI] (n z [FM,Gp,Ag,BJ,Cp,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaabb : t5bbaaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaab := (n t5bbaaaba [FM,Gp,GU,Ai,CI,DB] t5bbaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaab : t5bbaaab.all (blocked 4 t4) = true := by
  simp only [t5bbaaab, ReplayTree.all, n, ht5bbaaaba, ht5bbaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaaa := (n t5bbaaaa [FM,Gp,GA,Cp,EA,EP] t5bbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaa : t5bbaaa.all (blocked 4 t4) = true := by
  simp only [t5bbaaa, ReplayTree.all, n, ht5bbaaaa, ht5bbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaabaa := (n (n (n (n (n z [FM,Gp,Ah,Ai,BJ,CI] z) [FM,Gp,Ah,AA,BJ,Cp] z) [FM,Gp,Ai,AA,BJ,Eh] (n (n z [FM,Gp,Ai,AA,DB,El] z) [FM,Gp,Ai,AH,BJ,CI] z)) [FM,Gp,Ai,AL,BJ,CI] (n (n (n z [FM,Gp,Ai,AO,BF,CI] z) [FM,Gp,Ai,AO,BJ,CI] z) [FM,Gp,Ai,AO,Cd,CI] (n z [FM,Gp,Ai,AO,CI,CZ] z))) [FM,Gp,Ai,AO,CI,DB] (n (n (n (n z [FM,Gp,Ai,AO,CI,DK] z) [FM,Gp,Ai,AZ,BJ,CI] z) [FM,Gp,Ai,Bm,BJ,CI] (n (n z [FM,Gp,Ai,Bo,BF,CI] z) [FM,Gp,Ai,Bo,BJ,CI] z)) [FM,Gp,Ai,Bo,Cd,CI] (n (n (n z [FM,Gp,Ai,Bo,CI,CZ] z) [FM,Gp,Ai,Bo,CI,DB] z) [FM,Gp,Ai,Bo,CI,DK] (n z [FM,Gp,Ai,Bs,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabaa : t5bbaabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaabab := (n (n (n (n (n z [FM,Gp,Ai,Bx,BF,CI] z) [FM,Gp,Ai,Bx,BJ,CI] z) [FM,Gp,Ai,Bx,Cd,CI] (n (n z [FM,Gp,Ai,Bx,CI,CZ] z) [FM,Gp,Ai,Bx,CI,DB] z)) [FM,Gp,Ai,Bx,CI,DK] (n (n (n z [FM,Gp,Ai,BE,BJ,CI] z) [FM,Gp,Ai,BF,CI,DR] z) [FM,Gp,Ai,BF,CI,El] (n z [FM,Gp,Ai,BJ,CI,DR] z))) [FM,Gp,Ai,BJ,CI,Eh] (n (n (n (n z [FM,Gp,Ai,BJ,CI,El] z) [FM,Gp,Ai,BJ,CI,Ev] z) [FM,Gp,Ai,BJ,CI,Fs] (n z [FM,Gp,Ai,BJ,CI,Fz] z)) [FM,Gp,Ai,BJ,CI,FH] (n (n (n z [FM,Gp,Ai,BJ,Eh,Ew] z) [FM,Gp,Ai,BJ,El,Fe] z) [FM,Gp,Ai,Cd,CI,El] (n z [FM,Gp,Ai,Cg,Cp,DR] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabab : t5bbaabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaaba := (n t5bbaabaa [FM,Gp,Ai,Bw,BJ,CI] t5bbaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaaba : t5bbaaba.all (blocked 4 t4) = true := by
  simp only [t5bbaaba, ReplayTree.all, n, ht5bbaabaa, ht5bbaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaabba := (n (n (n (n (n z [FM,Gp,Ai,CI,DB,El] z) [FM,Gp,Ai,CI,DK,El] z) [FM,Gp,Ai,CI,El,EF] (n (n z [FM,Gp,Ap,AA,BJ,Cp] z) [FM,Gp,Aq,AA,BJ,Cp] z)) [FM,Gp,Ax,Bo,BJ,Cp] (n (n (n z [FM,Gp,Ax,Bx,BJ,Cp] z) [FM,Gp,AA,AH,BJ,Cp] z) [FM,Gp,AA,AL,BJ,Cp] (n z [FM,Gp,AA,AO,BF,Cp] z))) [FM,Gp,AA,AO,BJ,Cp] (n (n (n (n z [FM,Gp,AA,AO,BJ,CI] z) [FM,Gp,AA,AO,Cd,Cp] z) [FM,Gp,AA,AO,Cp,CZ] (n (n z [FM,Gp,AA,AO,Cp,DB] z) [FM,Gp,AA,AO,Cp,DK] z)) [FM,Gp,AA,AO,Cp,EF] (n (n (n z [FM,Gp,AA,AZ,BJ,Cp] z) [FM,Gp,AA,Bm,BJ,Cp] z) [FM,Gp,AA,Bo,BF,Cp] (n z [FM,Gp,AA,Bo,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabba : t5bbaabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaabbb := (n (n (n (n (n z [FM,Gp,AA,Bo,Cd,Cp] z) [FM,Gp,AA,Bo,Cp,CZ] z) [FM,Gp,AA,Bo,Cp,DB] (n (n z [FM,Gp,AA,Bo,Cp,DK] z) [FM,Gp,AA,Bo,Cp,EF] z)) [FM,Gp,AA,Bp,BJ,El] (n (n (n z [FM,Gp,AA,Bs,BJ,Cp] z) [FM,Gp,AA,Bw,BJ,Cp] z) [FM,Gp,AA,Bx,BF,Cp] (n z [FM,Gp,AA,Bx,BJ,Cp] z))) [FM,Gp,AA,Bx,BJ,CI] (n (n (n (n z [FM,Gp,AA,Bx,Cd,Cp] z) [FM,Gp,AA,Bx,Cp,CZ] z) [FM,Gp,AA,Bx,Cp,DB] (n z [FM,Gp,AA,Bx,Cp,DK] z)) [FM,Gp,AA,Bx,Cp,EF] (n (n (n z [FM,Gp,AA,BE,BJ,Cp] z) [FM,Gp,AA,BF,Cp,DR] z) [FM,Gp,AA,BJ,Cp,DR] (n z [FM,Gp,AA,Cp,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabbb : t5bbaabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbaabb := (n t5bbaabba [FM,Gp,AA,Bo,BJ,CI] t5bbaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaabb : t5bbaabb.all (blocked 4 t4) = true := by
  simp only [t5bbaabb, ReplayTree.all, n, ht5bbaabba, ht5bbaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaab := (n t5bbaaba [FM,Gp,Ai,CI,CZ,El] t5bbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaab : t5bbaab.all (blocked 4 t4) = true := by
  simp only [t5bbaab, ReplayTree.all, n, ht5bbaaba, ht5bbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaa := (n t5bbaaa [FM,Gp,Ag,BJ,CI] t5bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaa : t5bbaa.all (blocked 4 t4) = true := by
  simp only [t5bbaa, ReplayTree.all, n, ht5bbaaa, ht5bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabaaa := (n (n (n (n (n z [FM,Gp,Bo,Cp,CI,EF] z) [FM,Gq,GA,Ai,BJ,CH] z) [FM,Gq,GA,Ai,BJ,CI] (n (n z [FM,Gq,GA,Ai,Ck,Cp] z) [FM,Gq,GA,Az,BJ,Cp] z)) [FM,Gq,GA,AA,BJ,Cp] (n (n (n z [FM,Gq,GY,Ai,BJ,Cp] z) [FM,Gr,GA,Ai,CI,DK] z) [FM,Gr,GA,AA,Cp,DK] (n z [FM,Gr,GM,Ai,Cp,DB] z))) [FM,Gr,GU,Ai,CI,DB] (n (n (n (n z [FM,Gr,GU,AA,Cp,DB] z) [FM,Gr,Ai,Bo,Ca,Cp] z) [FM,Gr,Ai,Bo,Cd,CI] (n (n z [FM,Gr,Ai,Bx,BJ,CI] z) [FM,Gr,AA,Bo,Cd,Cp] z)) [FM,Gr,AA,Bx,BJ,Cp] (n (n (n z [FM,Gs,GA,Ai,BJ,CI] z) [FM,Gs,GA,AA,BJ,Cp] z) [FM,Gt,GA,Ai,CI,DK] (n z [FM,Gt,GA,AA,Cp,DK] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabaaa : t5bbabaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabaab := (n (n (n (n (n z [FM,Gt,AA,Bx,BJ,Cp] z) [FM,Gv,Ai,Bm,Cd,CI] z) [FM,Gv,Ai,Bw,BJ,CI] (n (n z [FM,Gv,AA,Bw,BJ,Cp] z) [FM,GA,GU,AA,Cp,Dy] z)) [FM,GA,Ai,AA,Cp,DG] (n (n (n z [FM,GA,Ai,Bm,Cd,CI] z) [FM,GA,Ai,Bo,CI,DK] z) [FM,GA,Ai,Bw,BJ,CI] (n z [FM,GA,Ai,Bx,CI,DK] z))) [FM,GA,Ai,BF,CI,DG] (n (n (n (n z [FM,GA,Ai,BJ,CI,DE] z) [FM,GA,Ai,BJ,CI,DG] z) [FM,GA,Ai,BR,CI,DE] (n z [FM,GA,Ai,BW,CI,Dy] z)) [FM,GA,Ai,BW,CI,DG] (n (n (n z [FM,GA,Ai,Cd,CI,Dy] z) [FM,GA,Ai,Cd,CI,DE] z) [FM,GA,Ai,Cg,Cp,DG] (n z [FM,GA,Ai,Cp,CI,DE] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabaab : t5bbabaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabaa := (n t5bbabaaa [FM,Gt,Ai,Bx,BJ,CI] t5bbabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabaa : t5bbabaa.all (blocked 4 t4) = true := by
  simp only [t5bbabaa, ReplayTree.all, n, ht5bbabaaa, ht5bbabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbababa := (n (n (n (n (n z [FM,GA,Ai,CI,Dy,DG] z) [FM,GA,Ai,CI,Dz,DK] z) [FM,GA,Ai,CI,DE] (n (n z [FM,GA,Ai,CI,DG] z) [FM,GA,Ai,CI,DH,DK] z)) [FM,GA,Ai,CI,DK,DM] (n (n (n z [FM,GA,Ai,CI,DK,DO] z) [FM,GA,AA,Bt,BJ,Cp] z) [FM,GA,AA,Bw,BJ,Cp] (n z [FM,GA,AA,Bx,Cp,DB] z))) [FM,GA,AA,Bx,Cp,DK] (n (n (n (n z [FM,GA,AA,BF,Cp,DG] z) [FM,GA,AA,BJ,Cp,DG] z) [FM,GA,AA,BW,Cp,Dy] (n (n z [FM,GA,AA,BW,Cp,DG] z) [FM,GA,AA,Cp,Dy,DG] z)) [FM,GA,AA,Cp,DG] (n (n (n z [FM,GA,AA,Cp,DH,DK] z) [FM,GI,AA,Bt,BJ,Cp] z) [FM,GP,Ai,Bm,BJ,CI] (n z [FM,GP,Ai,Bw,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbababa : t5bbababa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbababb := (n (n (n (n (n z [FM,GP,AA,Bw,BJ,Cp] z) [FM,GU,Ai,AA,Cp,Dy] z) [FM,GU,Ai,Cg,Cp,Dy] (n (n z [FM,GU,AA,Bm,BJ,Cp] z) [FM,GU,AA,Bo,Cp,DB] z)) [FM,GU,AA,Bt,BJ,Cp] (n (n (n z [FM,GU,AA,Bx,Cp,DB] z) [FM,GU,AA,BF,Cp,Dy] z) [FM,GU,AA,BJ,Cp,Dy] (n z [FM,GU,AA,Cp,Dy] z))) [FM,GU,AA,Cp,Dz,DB] (n (n (n (n z [FM,GX,Ai,Bm,Cd,Cp] z) [FM,GX,Ai,Bw,BJ,Cp] z) [FM,Ai,AA,Bt,BJ,Cp] (n z [FM,Ai,AA,Bw,BJ,Cp] z)) [FM,Ai,AA,Bx,Cp,DB] (n (n (n z [FM,Ai,AA,Bx,Cp,DK] z) [FM,Ai,Bm,Bw,BJ,CI] z) [FM,Ai,Bm,BJ,Cd,CI] (n z [FM,Ai,Bm,Cd,Cp,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbababb : t5bbababb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabab := (n t5bbababa [FM,GP,AA,Bm,BJ,Cp] t5bbababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabab : t5bbabab.all (blocked 4 t4) = true := by
  simp only [t5bbabab, ReplayTree.all, n, ht5bbababa, ht5bbababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbaba := (n t5bbabaa [FM,GA,Ai,Cp,CI,DG] t5bbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbaba : t5bbaba.all (blocked 4 t4) = true := by
  simp only [t5bbaba, ReplayTree.all, n, ht5bbabaa, ht5bbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabbaa := (n (n (n (n (n z [FM,Ai,Bo,Bp,Cd,CI] z) [FM,Ai,Bo,BJ,CI,DK] z) [FM,Ai,Bo,Cd,CI,DB] (n (n z [FM,Ai,Bo,Cd,CI,DK] z) [FM,Ai,Bo,Cp,CI,DK] z)) [FM,Ai,Bo,CI,DB,DK] (n (n (n z [FM,Ai,Bo,CI,DK] z) [FM,Ai,Bw,BJ,Cp,CI] z) [FM,Ai,Bw,BJ,CI] (n z [FM,Ai,Bx,By,BJ,CI] z))) [FM,Ai,Bx,BJ,CI,DK] (n (n (n (n z [FM,Ai,Bx,Cp,CI,DK] z) [FM,Ai,Bx,CI,DK] z) [FM,AA,Bm,Bw,BJ,Cp] (n (n z [FM,AA,Bo,Bx,Cp,DB] z) [FM,AA,Bp,Bx,BJ,Cp] z)) [FM,AA,Bt,BJ,Cp] (n (n (n z [FM,AA,Bw,BJ,Cp] z) [FM,AA,Bx,By,BJ,Cp] z) [FM,AA,Bx,BA,BJ,Cp] (n z [FM,AA,Bx,BD,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbaa : t5bbabbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabbab := (n (n (n (n (n z [FM,AA,Bx,BJ,Cp,DK] z) [FM,AA,Bx,Cp,DB] z) [FM,AA,Bx,Cp,DK] (n (n z [FN,Gg,GU,AA,BJ,Cp] z) [FN,Gp,GA,AA,BJ,Cp] z)) [FP,Gg,GA,Ai,Cd,CI] (n (n (n z [FP,Gg,GU,AA,BJ,Cp] z) [FQ,Gg,GA,Ai,Cd,CI] z) [FQ,Gp,GA,Ai,BJ,CI] (n z [FR,Gg,GA,Ai,Cd,CI] z))) [FR,Gg,GU,AA,BJ,Cp] (n (n (n (n z [FT,Gg,GA,Ai,CI,CZ] z) [FT,Gg,AA,AO,BJ,Cp] z) [FU,Gg,GA,Ai,BJ,Cp] (n z [FV,Gb,Gg,GA,Cp,EF] z)) [FV,Gb,Gg,Ai,BJ,El] (n (n (n z [FV,Gg,GA,Ai,Cp,Dk] z) [FV,Gg,GU,Ai,Cp,CZ] z) [FV,Gg,Ai,AO,Cd,Cp] (n z [FV,Gg,Ai,AZ,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbab : t5bbabbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabba := (n t5bbabbaa [FM,AA,Bx,BJ,Cp,DB] t5bbabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabba : t5bbabba.all (blocked 4 t4) = true := by
  simp only [t5bbabba, ReplayTree.all, n, ht5bbabbaa, ht5bbabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabbba := (n (n (n (n (n z [FV,Gk,GU,Ai,BJ,Cp] z) [FV,Gp,GA,Ai,Cp,CZ] z) [FV,Gp,Ai,AO,BJ,Cp] (n (n z [FV,Gu,GA,Ai,BJ,Cp] z) [FW,Gg,Gr,GA,Cp,EF] z)) [FW,Gg,Gr,Ai,BJ,El] (n (n (n z [FW,Gg,Gv,Ai,BJ,CI] z) [FW,Gg,Gv,AA,BJ,Cp] z) [FW,Gg,GA,Ai,BF,CI] (n z [FW,Gg,GA,Ai,BJ,CH] z))) [FW,Gg,GA,Ai,BJ,CI] (n (n (n (n z [FW,Gg,GA,Ai,Ca,CI] z) [FW,Gg,GA,Ai,Cd,CI] z) [FW,Gg,GA,Ai,CI,CZ] (n (n z [FW,Gg,GA,Ai,CI,Dh] z) [FW,Gg,GA,Ai,CI,DB] z)) [FW,Gg,GA,Ar,BJ,CI] (n (n (n z [FW,Gg,GA,Az,BJ,Cp] z) [FW,Gg,GA,AA,BF,Cp] z) [FW,Gg,GA,AA,BJ,Cp] (n z [FW,Gg,GA,AA,BJ,Cy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbba : t5bbabbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabbbb := (n (n (n (n (n z [FW,Gg,GA,AA,BJ,El] z) [FW,Gg,GA,AA,Ca,Cp] z) [FW,Gg,GA,AA,Cd,Cp] (n (n z [FW,Gg,GA,AA,Cp,CZ] z) [FW,Gg,GA,AA,Cp,Dh] z)) [FW,Gg,GA,AA,Cp,DB] (n (n (n z [FW,Gg,GA,AA,Cp,EF] z) [FW,Gg,GA,BJ,CI,EF] z) [FW,Gg,GA,Cp,CI,EF] (n z [FW,Gg,GM,Ai,BJ,CI] z))) [FW,Gg,GM,AA,BJ,Cp] (n (n (n (n z [FW,Gg,GU,Ai,BJ,CI] z) [FW,Gg,GU,AA,BJ,Cp] z) [FW,Gg,Ai,AA,BJ,El] (n z [FW,Gg,Ai,AO,BJ,CI] z)) [FW,Gg,Ai,AT,BJ,CI] (n (n (n z [FW,Gg,Ai,Bo,BJ,CI] z) [FW,Gg,Ai,BJ,CI,El] z) [FW,Gg,AA,AO,BJ,Cp] (n z [FW,Gg,AA,AT,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbbb : t5bbabbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbabbb := (n t5bbabbba [FW,Gg,GA,AA,BJ,CI] t5bbabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabbb : t5bbabbb.all (blocked 4 t4) = true := by
  simp only [t5bbabbb, ReplayTree.all, n, ht5bbabbba, ht5bbabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbabb := (n t5bbabba [FV,Gk,GA,Ai,Cd,Cp] t5bbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbabb : t5bbabb.all (blocked 4 t4) = true := by
  simp only [t5bbabb, ReplayTree.all, n, ht5bbabba, ht5bbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbab := (n t5bbaba [FM,Ai,Bm,Cd,CI] t5bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbab : t5bbab.all (blocked 4 t4) = true := by
  simp only [t5bbab, ReplayTree.all, n, ht5bbaba, ht5bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bba := (n t5bbaa [FM,Gp,Bo,BJ,CI,EF] t5bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bba : t5bba.all (blocked 4 t4) = true := by
  simp only [t5bba, ReplayTree.all, n, ht5bbaa, ht5bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbaaaa := (n (n (n (n (n z [FW,Gm,GA,Ai,BJ,CI] z) [FW,Gm,GA,AA,BJ,Cp] z) [FW,Gp,GA,Ai,BJ,CI] (n (n z [FW,Gp,GA,AA,BJ,Cp] z) [FW,Gq,GA,Ai,BJ,Cp] z)) [FW,Gr,GA,Ai,Cp,DB] (n (n (n z [FW,Gr,Ai,Bo,BJ,Cp] z) [FX,Gg,GA,Ai,CI,Dk] z) [FX,Gg,GA,AA,Cp,Dk] (n z [FX,Gg,GU,Ai,CI,CZ] z))) [FX,Gg,GU,AA,Cp,CZ] (n (n (n (n z [FX,Gg,Ai,AO,Cd,CI] z) [FX,Gg,Ai,AZ,BJ,CI] z) [FX,Gg,AA,AO,Cd,Cp] (n (n z [FX,Gg,AA,AZ,BJ,Cp] z) [FX,Gp,GA,Ai,CI,CZ] z)) [FX,Gp,GA,AA,Cp,CZ] (n (n (n z [FX,Gp,Ai,AO,BJ,CI] z) [FX,Gp,AA,AO,BJ,Cp] z) [FX,Gq,GA,Ai,BJ,Cp] (n z [FX,Gs,GA,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaaa : t5bbbaaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaaab := (n (n (n (n (n z [FY,Gg,GA,AA,BJ,Cp] z) [FZ,Gg,GA,Ai,BJ,CI] z) [FZ,Gg,GA,AA,BJ,Cp] (n (n z [Gb,Gg,Gv,Ai,CI,CZ] z) [Gb,Gg,Gv,AA,Cp,CZ] z)) [Gb,Gg,Gv,Be,BJ,CI] (n (n (n z [Gb,Gg,GA,Ai,BJ,Dr] z) [Gb,Gg,GA,Ai,CH,CZ] z) [Gb,Gg,GA,Ai,CI,CT] (n z [Gb,Gg,GA,Ai,CI,CV] z))) [Gb,Gg,GA,Ai,CI,CZ] (n (n (n (n z [Gb,Gg,GA,Az,Cp,CZ] z) [Gb,Gg,GA,AA,BF,Do] z) [Gb,Gg,GA,AA,BJ,Dl] (n z [Gb,Gg,GA,AA,Cp,CT] z)) [Gb,Gg,GA,AA,Cp,CV] (n (n (n z [Gb,Gg,GA,AA,Cp,CZ] z) [Gb,Gg,GA,AA,Cp,Fw] z) [Gb,Gg,GA,AA,CI,CZ] (n z [Gb,Gg,GA,Bb,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaab : t5bbbaaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaaa := (n t5bbbaaaa [FY,Gg,GA,Ai,BJ,CI] t5bbbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaa : t5bbbaaa.all (blocked 4 t4) = true := by
  simp only [t5bbbaaa, ReplayTree.all, n, ht5bbbaaaa, ht5bbbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbaaba := (n (n (n (n (n z [Gb,Gg,GA,CI,CZ,EF] z) [Gb,Gg,GA,CI,Do,EF] z) [Gb,Gg,GU,Ai,CI,CZ] (n (n z [Gb,Gg,GU,AA,Cp,CZ] z) [Gb,Gg,Ai,AH,BJ,CI] z)) [Gb,Gg,Ai,AL,BJ,CI] (n (n (n z [Gb,Gg,Ai,AO,BF,CI] z) [Gb,Gg,Ai,AO,BJ,CH] z) [Gb,Gg,Ai,AO,BJ,CI] (n z [Gb,Gg,Ai,AO,Cd,CI] z))) [Gb,Gg,Ai,AO,CI,CZ] (n (n (n (n z [Gb,Gg,Ai,AO,CI,Dk] z) [Gb,Gg,Ai,AO,CI,DB] z) [Gb,Gg,Ai,AZ,CI,CZ] (n (n z [Gb,Gg,Ai,Bo,CI,CZ] z) [Gb,Gg,Ai,BJ,CI,Fs] z)) [Gb,Gg,Ai,CI,CZ,El] (n (n (n z [Gb,Gg,Az,AO,BJ,Cp] z) [Gb,Gg,AA,AH,BJ,Cp] z) [Gb,Gg,AA,AL,BJ,Cp] (n z [Gb,Gg,AA,AO,BF,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaaba : t5bbbaaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaabb := (n (n (n (n (n z [Gb,Gg,AA,AO,BJ,CI] z) [Gb,Gg,AA,AO,BJ,El] z) [Gb,Gg,AA,AO,Cd,Cp] (n (n z [Gb,Gg,AA,AO,Cp,CZ] z) [Gb,Gg,AA,AO,Cp,Dk] z)) [Gb,Gg,AA,AO,Cp,DB] (n (n (n z [Gb,Gg,AA,AO,Cp,EF] z) [Gb,Gg,AA,AZ,Cp,CZ] z) [Gb,Gg,AA,Be,BJ,El] (n z [Gb,Gg,AA,Bo,Cp,CZ] z))) [Gc,Gg,GA,Ai,Cd,CI] (n (n (n (n z [Gc,Gg,GU,AA,BJ,Cp] z) [Gc,Gp,GA,Ai,BJ,CI] z) [Gc,Gp,GA,AA,BJ,Cp] (n z [Gd,Gg,GA,Ai,BJ,CI] z)) [Gd,Gp,GA,Ai,BJ,CI] (n (n (n z [Ge,Gg,GA,Ai,Cd,CI] z) [Ge,Gg,GU,AA,BJ,Cp] z) [Ge,Gp,GA,Ai,BJ,CI] (n z [Ge,Gp,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaabb : t5bbbaabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaab := (n t5bbbaaba [Gb,Gg,AA,AO,BJ,Cp] t5bbbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaab : t5bbbaab.all (blocked 4 t4) = true := by
  simp only [t5bbbaab, ReplayTree.all, n, ht5bbbaaba, ht5bbbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbaa := (n t5bbbaaa [Gb,Gg,GA,Bh,BJ,Cp] t5bbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaa : t5bbbaa.all (blocked 4 t4) = true := by
  simp only [t5bbbaa, ReplayTree.all, n, ht5bbbaaa, ht5bbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbabaa := (n (n (n (n (n z [Gf,Gp,GA,AA,BJ,Cp] z) [Gg,Gk,GU,AA,Cp,CZ] z) [Gg,Gk,Ai,AO,Cd,CI] (n (n z [Gg,Gm,GA,Ai,CI,CZ] z) [Gg,Gm,AA,AO,BJ,Cp] z)) [Gg,Gp,Gv,Ai,CI,CZ] (n (n (n z [Gg,Gp,GA,Ai,CI,CV] z) [Gg,Gp,GA,Ai,CI,CZ] z) [Gg,Gp,GA,AA,Cp,CV] (n z [Gg,Gp,GA,AA,CI,CZ] z))) [Gg,Gp,GA,CI,CZ,EF] (n (n (n (n z [Gg,Gp,GU,Ai,CI,CZ] z) [Gg,Gp,Ai,AL,BJ,CI] z) [Gg,Gp,Ai,AO,CI,CZ] (n (n z [Gg,Gp,Ai,Bo,CI,CZ] z) [Gg,Gp,Ai,Bx,CI,CZ] z)) [Gg,Gp,Ai,CI,CZ,El] (n (n (n z [Gg,Gp,AA,AL,BJ,Cp] z) [Gg,Gp,AA,AO,BF,Cp] z) [Gg,Gp,AA,AO,BJ,Cp] (n z [Gg,Gp,AA,AO,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabaa : t5bbbabaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbabab := (n (n (n (n (n z [Gg,Gp,AA,AO,Cd,Cp] z) [Gg,Gp,AA,AO,Cp,CZ] z) [Gg,Gp,AA,AO,Cp,DB] (n (n z [Gg,Gp,AA,AO,Cp,DK] z) [Gg,Gp,AA,AO,Cp,EF] z)) [Gg,Gr,GA,Ai,Cp,Dh] (n (n (n z [Gg,Gr,GM,Ai,Cp,CZ] z) [Gg,Gr,GU,Ai,CI,CZ] z) [Gg,Gr,GU,AA,Cp,CZ] (n z [Gg,Gr,Ai,AO,Ca,Cp] z))) [Gg,Gr,Ai,AO,Cd,CI] (n (n (n (n z [Gg,Gr,Ai,AT,BJ,Cp] z) [Gg,Gr,AA,AO,Cd,Cp] z) [Gg,Gu,GA,Ai,CI,CZ] (n z [Gg,Gu,GA,AA,Cp,CZ] z)) [Gg,Gu,Ai,AO,BJ,CI] (n (n (n z [Gg,Gu,AA,AO,BJ,Cp] z) [Gg,Gv,GP,Ai,CI,CZ] z) [Gg,Gv,Ai,AL,Cd,CI] (n z [Gg,Gv,Ai,Cd,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabab : t5bbbabab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbaba := (n t5bbbabaa [Gg,Gp,AA,AO,BJ,El] t5bbbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbaba : t5bbbaba.all (blocked 4 t4) = true := by
  simp only [t5bbbaba, ReplayTree.all, n, ht5bbbabaa, ht5bbbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbabba := (n (n (n (n (n z [Gg,GA,GP,Ai,CI,CZ] z) [Gg,GA,GU,AA,Cp,CV] z) [Gg,GA,GU,AA,CI,CZ] (n (n z [Gg,GA,Ai,AL,Cd,CI] z) [Gg,GA,Ai,AO,CI,Dk] z)) [Gg,GA,Ai,Be,CI,Dk] (n (n (n z [Gg,GA,Ai,BJ,CI,Dd] z) [Gg,GA,Ai,BJ,CI,Dh] z) [Gg,GA,Ai,BR,CI,CZ] (n z [Gg,GA,Ai,BR,CI,Dd] z))) [Gg,GA,Ai,BW,CI,CV] (n (n (n (n z [Gg,GA,Ai,BW,CI,CZ] z) [Gg,GA,Ai,Ca,CI,CZ] z) [Gg,GA,Ai,Ca,CI,Dh] (n (n z [Gg,GA,Ai,Cd,CI,CV] z) [Gg,GA,Ai,Cd,CI,CZ] z)) [Gg,GA,Ai,Cd,CI,Dd] (n (n (n z [Gg,GA,Ai,Cf,Cp,CZ] z) [Gg,GA,Ai,Cf,CI,CZ] z) [Gg,GA,Ai,Ch,CI,CZ] (n z [Gg,GA,Ai,Cp,CI,Dd] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabba : t5bbbabba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbabbb := (n (n (n (n (n z [Gg,GA,Ai,CH,CZ,Dk] z) [Gg,GA,Ai,CI,CV,Dg] z) [Gg,GA,Ai,CI,CZ,Dh] (n (n z [Gg,GA,Ai,CI,CZ,Dk] z) [Gg,GA,Ai,CI,CZ,DK] z)) [Gg,GA,Ai,CI,CZ,DP] (n (n (n z [Gg,GA,Ai,CI,Dd] z) [Gg,GA,Ai,CI,Dh] z) [Gg,GA,Ai,CI,Di,Dk] (n z [Gg,GA,Ai,CI,Dk,Do] z))) [Gg,GA,Ai,CI,Dk,Dq] (n (n (n (n z [Gg,GA,Ai,CI,Dk,Dt] z) [Gg,GA,Ai,CI,Dk,Dv] z) [Gg,GA,Ai,CI,Dk,Fj] (n z [Gg,GA,Ai,CI,Dk,Fw] z)) [Gg,GA,AA,AO,BW,Cp] (n (n (n z [Gg,GA,AA,AO,Cd,CI] z) [Gg,GA,AA,AR,BJ,Cp] z) [Gg,GA,AA,AT,BJ,Cp] (n z [Gg,GA,AA,AZ,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabbb : t5bbbabbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbabb := (n t5bbbabba [Gg,GA,Ai,Cp,CI,Dh] t5bbbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbabb : t5bbbabb.all (blocked 4 t4) = true := by
  simp only [t5bbbabb, ReplayTree.all, n, ht5bbbabba, ht5bbbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbab := (n t5bbbaba [Gg,Gv,Ai,CI,CZ,Dk] t5bbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbab : t5bbbab.all (blocked 4 t4) = true := by
  simp only [t5bbbab, ReplayTree.all, n, ht5bbbaba, ht5bbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbba := (n t5bbbaa [Gf,Gg,GA,AA,BJ,Cp] t5bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbba : t5bbba.all (blocked 4 t4) = true := by
  simp only [t5bbba, ReplayTree.all, n, ht5bbbaa, ht5bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbaaa := (n (n (n (n (n z [Gg,GA,AA,Cd,CI,CZ] z) [Gg,GA,AA,Cp,CV,Dg] z) [Gg,GA,AA,CI,CZ,Dk] (n (n z [Gg,GA,Cd,CI,CZ,EF] z) [Gg,GA,CI,CZ,Dk,EF] z)) [Gg,GI,AA,AO,BJ,Cp] (n (n (n z [Gg,GI,AA,AR,BJ,Cp] z) [Gg,GM,AA,AO,BJ,Cp] z) [Gg,GM,AA,AT,BJ,Cp] (n z [Gg,GP,GX,Ai,Cp,CZ] z))) [Gg,GP,Ai,AL,BJ,CI] (n (n (n (n z [Gg,GP,Ai,BJ,CI,CZ] z) [Gg,GP,Ai,Cp,CI,CZ] z) [Gg,GP,Ai,CI,CZ] (n (n z [Gg,GP,AA,AL,BJ,Cp] z) [Gg,GP,AA,AO,BJ,Cp] z)) [Gg,GU,GX,Ai,Cp,CZ] (n (n (n z [Gg,GU,GZ,AA,Cp,CZ] z) [Gg,GU,Hc,AA,Cp,CZ] z) [Gg,GU,Ai,Au,CI,CZ] (n z [Gg,GU,Ai,AA,Cp,CV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaaa : t5bbbbaaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbaab := (n (n (n (n (n z [Gg,GU,Ai,Cd,CI,CZ] z) [Gg,GU,Ai,Cg,Cp,CV] z) [Gg,GU,Ai,Cg,Cp,CZ] (n (n z [Gg,GU,Ai,Cl,CI,CZ] z) [Gg,GU,Ai,CI,CZ,Di] z)) [Gg,GU,Ai,CI,CZ,Dk] (n (n (n z [Gg,GU,AA,AL,BJ,Cp] z) [Gg,GU,AA,AO,BF,Cp] z) [Gg,GU,AA,AO,BJ,Cp] (n z [Gg,GU,AA,AO,BJ,CI] z))) [Gg,GU,AA,AO,BJ,El] (n (n (n (n z [Gg,GU,AA,AO,Cd,Cp] z) [Gg,GU,AA,AO,Cp,CZ] z) [Gg,GU,AA,AO,Cp,DB] (n z [Gg,GU,AA,AO,Cp,EF] z)) [Gg,GU,AA,AR,BJ,Cp] (n (n (n z [Gg,GU,AA,AZ,Cp,CZ] z) [Gg,GU,AA,BF,Cp,CV] z) [Gg,GU,AA,BJ,Cp,CV] (n z [Gg,GU,AA,BJ,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaab : t5bbbbaab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbaa := (n t5bbbbaaa [Gg,GU,Ai,AA,CI,CZ] t5bbbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaa : t5bbbbaa.all (blocked 4 t4) = true := by
  simp only [t5bbbbaa, ReplayTree.all, n, ht5bbbbaaa, ht5bbbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbaba := (n (n (n (n (n z [Gg,GU,AA,Cp,CV] z) [Gg,GU,AA,Cp,CZ,Do] z) [Gg,GU,AA,CI,CZ] (n (n z [Gg,GW,Ai,AO,BJ,Cp] z) [Gg,GW,AA,AO,BJ,Cp] z)) [Gg,GX,Ai,AL,Cd,Cp] (n (n (n z [Gg,GX,Ai,AO,Cd,Cp] z) [Gg,GZ,AA,AO,Cd,Cp] z) [Gg,Ha,AA,AO,BJ,Cp] (n z [Gg,Ai,AA,AO,BW,Cp] z))) [Gg,Ai,AA,AO,Cd,CI] (n (n (n (n z [Gg,Ai,AA,AR,BJ,Cp] z) [Gg,Ai,AA,AT,BJ,Cp] z) [Gg,Ai,AA,AZ,Cp,CZ] (n (n z [Gg,Ai,AL,AX,BJ,CI] z) [Gg,Ai,AL,BJ,Cd,CI] z)) [Gg,Ai,AL,Cd,Cp,CI] (n (n (n z [Gg,Ai,AL,Cd,CI] z) [Gg,Ai,AO,Be,Cd,CI] z) [Gg,Ai,AO,BJ,CI,Dk] (n z [Gg,Ai,AO,BW,Cg,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbaba : t5bbbbaba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbabb := (n (n (n (n (n z [Gg,Ai,AO,Cd,Cl,CI] z) [Gg,Ai,AO,Cd,Cn,CI] z) [Gg,Ai,AO,Cd,CI,CZ] (n (n z [Gg,Ai,AO,Cd,CI,Dk] z) [Gg,Ai,AO,Cp,CI,Dk] z)) [Gg,Ai,AO,CI,CZ,Dk] (n (n (n z [Gg,Ai,AO,CI,Dk] z) [Gg,Ai,Bo,Cd,CI,CZ] z) [Gg,Ai,Bo,CI,CZ,Dk] (n z [Gg,Ai,Cd,CI,CZ,El] z))) [Gg,Ai,CI,CZ,Dk,El] (n (n (n (n z [Gg,Az,AO,AZ,BJ,Cp] z) [Gg,AA,AL,AX,BJ,Cp] z) [Gg,AA,AO,AT,BJ,Cp] (n z [Gg,AA,AO,AV,Cd,Cp] z)) [Gg,AA,AO,AZ,BF,Cp] (n (n (n z [Gg,AA,AO,AZ,BJ,Cp] z) [Gg,AA,AO,AZ,BJ,CI] z) [Gg,AA,AO,AZ,BJ,El] (n z [Gg,AA,AO,AZ,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbabb : t5bbbbabb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbab := (n t5bbbbaba [Gg,Ai,AO,Cd,Cg,Cp] t5bbbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbab : t5bbbbab.all (blocked 4 t4) = true := by
  simp only [t5bbbbab, ReplayTree.all, n, ht5bbbbaba, ht5bbbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbba := (n t5bbbbaa [Gg,GU,AA,Cp,CI,CZ] t5bbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbba : t5bbbba.all (blocked 4 t4) = true := by
  simp only [t5bbbba, ReplayTree.all, n, ht5bbbbaa, ht5bbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbbaa := (n (n (n (n (n z [Gg,AA,AO,AZ,Cp,DB] z) [Gg,AA,AO,AZ,Cp,EF] z) [Gg,AA,AO,Bx,BJ,Cp] (n (n z [Gg,AA,AO,BE,BJ,Cp] z) [Gg,AA,AO,BF,BW,Cp] z)) [Gg,AA,AO,BJ,BW,Cp] (n (n (n z [Gg,AA,AO,BJ,Cd,CI] z) [Gg,AA,AO,BW,Cp] z) [Gg,AA,AO,Cd,Cp,CA] (n z [Gg,AA,AO,Cd,Cp,CI] z))) [Gg,AA,AO,Cd,CI] (n (n (n (n z [Gg,AA,AR,BJ,Cp] z) [Gg,AA,AT,BJ,Cp] z) [Gg,AA,AV,AZ,BJ,Cp] (n (n z [Gg,AA,AZ,Be,BJ,Cp] z) [Gg,AA,AZ,Bg,BJ,Cp] z)) [Gg,AA,AZ,Bk,BJ,Cp] (n (n (n z [Gg,AA,AZ,Bl,BJ,Cp] z) [Gg,AA,AZ,BJ,Cp,CZ] z) [Gg,AA,AZ,BJ,Cp,Do] (n z [Gg,AA,AZ,BJ,Cp,Fj] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbaa : t5bbbbbaa.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbbab := (n (n (n (n (n z [Gg,AA,AZ,Cp,CZ] z) [Gk,Gp,GA,Ai,CI,CZ] z) [Gk,Gp,GA,AA,Cp,CZ] (n (n z [Gk,Gp,Ai,AO,BJ,CI] z) [Gk,Gp,AA,AO,BJ,Cp] z)) [Gm,GA,Ai,BJ,CI,CZ] (n (n (n z [Gm,GA,Ai,Cp,CI,CZ] z) [Gm,GA,Ai,CI,CZ] z) [Gm,GA,AA,AO,BJ,Cp] (n z [Gm,Ai,AA,AO,BJ,Cp] z))) [Gm,AA,AO,BJ,Cp] (n (n (n (n z [Gp,Gr,GA,Ai,CI,CZ] z) [Gp,Gr,GA,AA,Cp,CZ] z) [Gp,Gr,Ai,AO,BJ,CI] (n z [Gp,Gr,AA,AO,BJ,Cp] z)) [Gp,Gv,Ai,AL,BJ,CI] (n (n (n z [Gp,Gv,AA,AL,BJ,Cp] z) [Gp,GA,Ai,AA,Cp,CV] z) [Gp,GA,Ai,AL,BJ,CI] (n z [Gp,GA,Ai,AO,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbab : t5bbbbbab.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbba := (n t5bbbbbaa [Gg,AA,AZ,BJ,Cp,Fs] t5bbbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbba : t5bbbbba.all (blocked 4 t4) = true := by
  simp only [t5bbbbba, ReplayTree.all, n, ht5bbbbbaa, ht5bbbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbbba := (n (n (n (n (n z [Gp,GA,Ai,Bo,CI,CZ] z) [Gp,GA,Ai,Bp,CI,CZ] z) [Gp,GA,Ai,BF,CI,CV] (n (n z [Gp,GA,Ai,BJ,CI,CV] z) [Gp,GA,Ai,Cg,Cp,CV] z)) [Gp,GA,Ai,Cp,CI,CV] (n (n (n z [Gp,GA,Ai,CI,CV] z) [Gp,GA,Ai,CI,CZ,Do] z) [Gp,GA,Ai,CI,CZ,Dt] (n z [Gp,GA,Ai,CI,CZ,Dz] z))) [Gp,GA,Ai,CI,CZ,DM] (n (n (n (n z [Gp,GA,AA,AL,BJ,Cp] z) [Gp,GA,AA,AO,Cp,CZ] z) [Gp,GA,AA,AO,Cp,DB] (n (n z [Gp,GA,AA,BF,Cp,CV] z) [Gp,GA,AA,BJ,Cp,CV] z)) [Gp,GA,AA,Cp,CV] (n (n (n z [Gp,GA,AA,Cp,CZ,Do] z) [Gp,GX,Ai,AL,BJ,Cp] z) [Gp,Ai,AA,AL,BJ,Cp] (n z [Gp,Ai,AA,AO,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbba : t5bbbbbba.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbbbb := (n (n (n (n (n z [Gp,Ai,AL,BJ,Cp,CI] z) [Gp,Ai,AL,BJ,CI] z) [Gp,Ai,AO,Be,BJ,CI] (n (n z [Gp,Ai,AO,BJ,CI,CZ] z) [Gp,Ai,AO,Cp,CI,CZ] z)) [Gp,Ai,AO,CI,CZ] (n (n (n z [Gp,Ai,Bo,BJ,CI,CZ] z) [Gp,Ai,Bo,Cp,CI,CZ] z) [Gp,Ai,Bo,CI,CZ] (n z [Gp,AA,AL,BJ,Cp] z))) [Gp,AA,AO,Be,BJ,Cp] (n (n (n (n z [Gp,AA,AO,Bk,BJ,Cp] z) [Gp,AA,AO,Bp,BJ,Cp] z) [Gp,AA,AO,BA,BJ,Cp] (n z [Gp,AA,AO,BJ,Cp,CZ] z)) [Gp,AA,AO,BJ,Cp,Do] (n (n (n z [Gp,AA,AO,BJ,Cp,Dz] z) [Gp,AA,AO,BJ,Cp,DB] z) [Gp,AA,AO,Cp,CZ] (n z [Gp,AA,AO,Cp,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbbb : t5bbbbbbb.all (blocked 4 t4) = true := by
  decide +kernel
def t5bbbbbb := (n t5bbbbbba [Gp,Ai,AA,AO,Cp,DB] t5bbbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbbb : t5bbbbbb.all (blocked 4 t4) = true := by
  simp only [t5bbbbbb, ReplayTree.all, n, ht5bbbbbba, ht5bbbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbbb := (n t5bbbbba [Gp,GA,Ai,Be,CI,CZ] t5bbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbbb : t5bbbbb.all (blocked 4 t4) = true := by
  simp only [t5bbbbb, ReplayTree.all, n, ht5bbbbba, ht5bbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbbb := (n t5bbbba [Gg,AA,AO,AZ,Cp,CZ] t5bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbbb : t5bbbb.all (blocked 4 t4) = true := by
  simp only [t5bbbb, ReplayTree.all, n, ht5bbbba, ht5bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bbb := (n t5bbba [Gg,GA,AA,BW,Cp,CV] t5bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bbb : t5bbb.all (blocked 4 t4) = true := by
  simp only [t5bbb, ReplayTree.all, n, ht5bbba, ht5bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5bb := (n t5bba [FW,Gg,AA,Bo,BJ,Cp] t5bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5bb : t5bb.all (blocked 4 t4) = true := by
  simp only [t5bb, ReplayTree.all, n, ht5bba, ht5bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5b := (n t5ba [FM,Gp,GA,AA,BW,Cp] t5bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5b : t5b.all (blocked 4 t4) = true := by
  simp only [t5b, ReplayTree.all, n, ht5ba, ht5bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t5 := (n t5a [CQ,Gi,Ai,AO,Cd,Cp] t5b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht5 : t5.all (blocked 4 t4) = true := by
  simp only [t5, ReplayTree.all, n, ht5a, ht5b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s5 : sound 5 t5 := layer_sound s4 ht5
def t6aaaaaaa := (n (n (n (n (n z [Aa,BB,CQ,FM,Gg,El,EF] z) [Aa,BB,Gg,GA,Ai,CI,CZ] z) [Aa,BB,Gg,AA,AO,BJ,Cp] (n (n z [Aa,CQ,Gg,GU,Ai,Cp,CZ] z) [Aa,CQ,Gg,Ai,AO,Cd,Cp] z)) [Aa,FM,Gg,GA,Ai,Cd,CI] (n (n (n z [Aa,FM,Gg,GU,AA,BJ,Cp] z) [Aa,FM,Gp,GA,Ai,BJ,CI] z) [Aa,FM,Gp,GA,AA,BJ,Cp] (n (n z [Ab,BB,CQ,FM,Gg,El,EF] z) [Ab,BB,Gg,GA,Ai,CI,CZ] z))) [Ab,BB,Gg,AA,AO,BJ,Cp] (n (n (n (n z [Ab,CQ,Gg,GU,Ai,Cp,CZ] z) [Ab,CQ,Gg,Ai,AO,Cd,Cp] z) [Ab,FM,Gg,GA,Ai,Cd,CI] (n (n z [Ab,FM,Gg,GU,AA,BJ,Cp] z) [Ab,FM,Gp,GA,Ai,BJ,CI] z)) [Ab,FM,Gp,GA,AA,BJ,Cp] (n (n (n z [Ci,BB,CQ,FM,Gg,El,EF] z) [Ci,BB,Gg,GA,Ai,CI,CZ] z) [Ci,BB,Gg,AA,AO,BJ,Cp] (n z [Ci,CQ,Gg,GU,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaaa : t6aaaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaaab := (n (n (n (n (n z [Ci,FM,Gg,GA,Ai,Cd,CI] z) [Ci,FM,Gg,GU,AA,BJ,Cp] z) [Ci,FM,Gp,GA,Ai,BJ,CI] (n (n z [Ci,FM,Gp,GA,AA,BJ,Cp] z) [Ep,BB,CQ,FM,Gg,El,EF] z)) [Ep,BB,Gg,GA,Ai,CI,CZ] (n (n (n z [Ep,BB,Gg,AA,AO,BJ,Cp] z) [Ep,CQ,Gg,GU,Ai,Cp,CZ] z) [Ep,CQ,Gg,Ai,AO,Cd,Cp] (n (n z [Ep,FM,Gg,GA,Ai,Cd,CI] z) [Ep,FM,Gg,GU,AA,BJ,Cp] z))) [Ep,FM,Gp,GA,Ai,BJ,CI] (n (n (n (n z [Ep,FM,Gp,GA,AA,BJ,Cp] z) [FO,BB,CQ,FM,Gg,El,EF] z) [FO,BB,Gg,GA,Ai,CI,CZ] (n (n z [FO,BB,Gg,AA,AO,BJ,Cp] z) [FO,CQ,Gg,GU,Ai,Cp,CZ] z)) [FO,CQ,Gg,Ai,AO,Cd,Cp] (n (n (n z [FO,FM,Gg,GA,Ai,Cd,CI] z) [FO,FM,Gg,GU,AA,BJ,Cp] z) [FO,FM,Gp,GA,Ai,BJ,CI] (n z [FO,FM,Gp,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaab : t6aaaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaaa := (n t6aaaaaaa [Ci,CQ,Gg,Ai,AO,Cd,Cp] t6aaaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaa : t6aaaaaa.all (blocked 5 t5) = true := by
  simp only [t6aaaaaa, ReplayTree.all, n, ht6aaaaaaa, ht6aaaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaaaba := (n (n (n (n (n z [Ga,BB,Gg,GA,Ai,CI,CZ] z) [Ga,BB,Gg,AA,AO,BJ,Cp] z) [Ga,CQ,Gg,GU,Ai,Cp,CZ] (n (n z [Ga,CQ,Gg,Ai,AO,Cd,Cp] z) [Ga,FM,Gg,GA,Ai,Cd,CI] z)) [Ga,FM,Gg,GU,AA,BJ,Cp] (n (n (n z [Ga,FM,Gp,GA,Ai,BJ,CI] z) [Ga,FM,Gp,GA,AA,BJ,Cp] z) [Gl,BB,CQ,FM,Gg,El,EF] (n (n z [Gl,BB,Gg,GA,Ai,CI,CZ] z) [Gl,BB,Gg,AA,AO,BJ,Cp] z))) [Gl,CQ,Gg,GU,Ai,Cp,CZ] (n (n (n (n z [Gl,CQ,Gg,Ai,AO,Cd,Cp] z) [Gl,FM,Gg,GA,Ai,Cd,CI] z) [Gl,FM,Gg,GU,AA,BJ,Cp] (n (n z [Gl,FM,Gp,GA,Ai,BJ,CI] z) [Gl,FM,Gp,GA,AA,BJ,Cp] z)) [Gw,BB,CQ,FM,Gg,El,EF] (n (n (n z [Gw,BB,Gg,GA,Ai,CI,CZ] z) [Gw,BB,Gg,AA,AO,BJ,Cp] z) [Gw,CQ,Gg,GU,Ai,Cp,CZ] (n z [Gw,CQ,Gg,Ai,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaaba : t6aaaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaabb := (n (n (n (n (n z [Gw,FM,Gg,GU,AA,BJ,Cp] z) [Gw,FM,Gp,GA,Ai,BJ,CI] z) [Gw,FM,Gp,GA,AA,BJ,Cp] (n (n z [GH,BB,CQ,FM,Gg,El,EF] z) [GH,BB,Gg,GA,Ai,CI,CZ] z)) [GH,BB,Gg,AA,AO,BJ,Cp] (n (n (n z [GH,CQ,Gg,GU,Ai,Cp,CZ] z) [GH,CQ,Gg,Ai,AO,Cd,Cp] z) [GH,FM,Gg,GA,Ai,Cd,CI] (n (n z [GH,FM,Gg,GU,AA,BJ,Cp] z) [GH,FM,Gp,GA,Ai,BJ,CI] z))) [GH,FM,Gp,GA,AA,BJ,Cp] (n (n (n (n z [GS,CQ,Gg,Ai,AO,Cd,Cp] z) [Ac,BB,CQ,FM,Gg,El,EF] z) [Ac,BB,Gg,GA,Ai,CI,CZ] (n (n z [Ac,BB,Gg,AA,AO,BJ,Cp] z) [Ac,CQ,Gg,GU,Ai,Cp,CZ] z)) [Ac,CQ,Gg,Ai,AO,Cd,Cp] (n (n (n z [Ac,FM,Gg,GA,Ai,Cd,CI] z) [Ac,FM,Gg,GU,AA,BJ,Cp] z) [Ac,FM,Gp,GA,Ai,BJ,CI] (n z [Ac,FM,Gp,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaabb : t6aaaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaab := (n t6aaaaaba [Gw,FM,Gg,GA,Ai,Cd,CI] t6aaaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaab : t6aaaaab.all (blocked 5 t5) = true := by
  simp only [t6aaaaab, ReplayTree.all, n, ht6aaaaaba, ht6aaaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaaa := (n t6aaaaaa [Ga,BB,CQ,FM,Gg,El,EF] t6aaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaa : t6aaaaa.all (blocked 5 t5) = true := by
  simp only [t6aaaaa, ReplayTree.all, n, ht6aaaaaa, ht6aaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaabaa := (n (n (n (n (n z [Ay,AJ,FM,Gg,GA,Cp,EF] z) [Ay,AJ,FM,Gg,Ai,BJ,El] z) [Ay,AJ,Gg,GA,Ai,Cp,CZ] (n (n z [Ay,AJ,Gg,Ai,AO,BJ,Cp] z) [Ay,BB,CQ,FM,Gg,El,EF] z)) [Ay,BB,FX,Gg,GA,Cp,EF] (n (n (n z [Ay,BB,FX,Gg,Ai,BJ,El] z) [Ay,BB,Gg,GA,Ai,CI,CZ] z) [Ay,BB,Gg,GA,AA,Cp,CZ] (n (n z [Ay,BB,Gg,Ai,AO,BJ,CI] z) [Ay,BB,Gg,AA,AO,BJ,Cp] z))) [Ay,CQ,Gg,GU,Ai,Cp,CZ] (n (n (n (n z [Ay,CQ,Gg,Ai,AO,Cd,Cp] z) [Ay,FM,Gg,GA,Ai,Cd,CI] z) [Ay,FM,Gg,GU,AA,BJ,Cp] (n (n z [Ay,FM,Gp,GA,Ai,BJ,CI] z) [Ay,FM,Gp,GA,AA,BJ,Cp] z)) [Ay,FX,Gp,GA,Ai,BJ,Cp] (n (n (n z [AJ,BB,CQ,FM,Gg,El,EF] z) [AJ,BB,Gg,GA,Ai,CI,CZ] z) [AJ,BB,Gg,AA,AO,BJ,Cp] (n z [AJ,CQ,FM,Gg,Gv,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabaa : t6aaaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaabab := (n (n (n (n (n z [AJ,CQ,FM,Gg,GA,Cp,EA] z) [AJ,CQ,FM,Gg,GA,Cp,EF] z) [AJ,CQ,FM,Gg,GA,Cp,EL] (n (n z [AJ,CQ,FM,Gg,GA,Cy,EF] z) [AJ,CQ,FM,Gg,GA,El,EF] z)) [AJ,CQ,FM,Gg,GM,Cp,EF] (n (n (n z [AJ,CQ,FM,Gg,Ag,BJ,Cp] z) [AJ,CQ,FM,Gg,Ai,BF,El] z) [AJ,CQ,FM,Gg,Ai,BJ,Eh] (n (n z [AJ,CQ,FM,Gg,Ai,BJ,El] z) [AJ,CQ,FM,Gg,Ai,BJ,Et] z))) [AJ,CQ,FM,Gg,Ai,Ca,El] (n (n (n (n z [AJ,CQ,FM,Gg,Ai,DB,El] z) [AJ,CQ,FM,Gg,Ai,El,EF] z) [AJ,CQ,FM,Gg,Ar,BJ,El] (n (n z [AJ,CQ,FM,Gg,Bo,Cp,EF] z) [AJ,CQ,FM,Gg,BJ,El,EF] z)) [AJ,CQ,FM,Gg,Cp,El,EF] (n (n (n z [AJ,CQ,FM,Gg,El,EF] z) [AJ,CQ,FM,Gm,GA,Cp,EF] z) [AJ,CQ,FM,Gm,Ai,BJ,El] (n z [AJ,CQ,FM,GA,Ai,Cp,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabab : t6aaaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaaba := (n t6aaaabaa [AJ,CQ,FM,Gg,GA,Ai,Co] t6aaaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaaba : t6aaaaba.all (blocked 5 t5) = true := by
  simp only [t6aaaaba, ReplayTree.all, n, ht6aaaabaa, ht6aaaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaabba := (n (n (n (n (n z [AJ,CQ,FM,Ai,Bo,Cp,DB] z) [AJ,CQ,FW,Gg,GA,Cp,EF] z) [AJ,CQ,FW,Gg,Ai,BJ,El] (n (n z [AJ,CQ,Gg,Gv,Ai,Cp,CZ] z) [AJ,CQ,Gg,GA,Ai,Cp,CV] z)) [AJ,CQ,Gg,GA,Ai,Cp,CZ] (n (n (n z [AJ,CQ,Gg,GA,Ai,Cp,Dh] z) [AJ,CQ,Gg,GA,Ai,Cy,CZ] z) [AJ,CQ,Gg,GA,Ai,CI,CZ] (n (n z [AJ,CQ,Gg,GA,Ar,Cp,CZ] z) [AJ,CQ,Gg,GA,AA,Cp,CZ] z))) [AJ,CQ,Gg,GA,AO,Cp,EF] (n (n (n (n z [AJ,CQ,Gg,GA,Cp,CZ,EF] z) [AJ,CQ,Gg,GM,Ai,Cp,CZ] z) [AJ,CQ,Gg,GU,Ai,Cp,CZ] (n (n z [AJ,CQ,Gg,Ai,AL,BJ,Cp] z) [AJ,CQ,Gg,Ai,AO,BF,Cp] z)) [AJ,CQ,Gg,Ai,AO,BJ,Cp] (n (n (n z [AJ,CQ,Gg,Ai,AO,BJ,Cy] z) [AJ,CQ,Gg,Ai,AO,BJ,CI] z) [AJ,CQ,Gg,Ai,AO,BJ,El] (n z [AJ,CQ,Gg,Ai,AO,Ca,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabba : t6aaaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaabbb := (n (n (n (n (n z [AJ,CQ,Gg,Ai,AO,Cp,CZ] z) [AJ,CQ,Gg,Ai,AO,Cp,DB] z) [AJ,CQ,Gg,Ai,AO,Cp,EF] (n (n z [AJ,CQ,Gg,Ai,AT,BJ,Cp] z) [AJ,CQ,Gg,Ai,Bo,Cp,CZ] z)) [AJ,CQ,Gg,Ai,BJ,CZ,El] (n (n (n z [AJ,CQ,Gg,Ai,Cp,CZ,El] z) [AJ,CQ,Gg,Ar,AO,BJ,Cp] z) [AJ,CQ,Gg,AA,AO,BJ,Cp] (n z [AJ,CQ,Gm,GA,Ai,Cp,CZ] z))) [AJ,CQ,Gm,Ai,AO,BJ,Cp] (n (n (n (n z [AJ,DI,FM,Gg,GA,Cp,EF] z) [AJ,DI,FM,Gg,Ai,BJ,El] z) [AJ,FL,Gg,GA,Ai,BJ,Cp] (n (n z [AJ,FM,Gg,Gr,GA,Cp,EF] z) [AJ,FM,Gg,Gr,Ai,BJ,El] z)) [AJ,FM,Gg,Gv,Ai,BJ,CI] (n (n (n z [AJ,FM,Gg,Gv,AA,BJ,Cp] z) [AJ,FM,Gg,GA,Ai,BF,CI] z) [AJ,FM,Gg,GA,Ai,BJ,Cw] (n z [AJ,FM,Gg,GA,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabbb : t6aaaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaaabb := (n t6aaaabba [AJ,CQ,Gg,Ai,AO,Cd,Cp] t6aaaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaabb : t6aaaabb.all (blocked 5 t5) = true := by
  simp only [t6aaaabb, ReplayTree.all, n, ht6aaaabba, ht6aaaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaab := (n t6aaaaba [AJ,CQ,FM,Ai,Bm,BJ,Cp] t6aaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaab : t6aaaab.all (blocked 5 t5) = true := by
  simp only [t6aaaab, ReplayTree.all, n, ht6aaaaba, ht6aaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaa := (n t6aaaaa [An,CQ,Gg,GU,Ai,Cp,CZ] t6aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaa : t6aaaa.all (blocked 5 t5) = true := by
  simp only [t6aaaa, ReplayTree.all, n, ht6aaaaa, ht6aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabaaa := (n (n (n (n (n z [AJ,FM,Gg,GA,Ai,Cd,CI] z) [AJ,FM,Gg,GA,Ai,CI,CZ] z) [AJ,FM,Gg,GA,Ai,CI,DB] (n (n z [AJ,FM,Gg,GA,Ao,BJ,Cp] z) [AJ,FM,Gg,GA,Ar,BJ,CI] z)) [AJ,FM,Gg,GA,AA,BF,Cp] (n (n (n z [AJ,FM,Gg,GA,AA,BJ,Cp] z) [AJ,FM,Gg,GA,AA,BJ,Cy] z) [AJ,FM,Gg,GA,AA,BJ,CI] (n (n z [AJ,FM,Gg,GA,AA,BJ,El] z) [AJ,FM,Gg,GA,AA,Ca,Cp] z))) [AJ,FM,Gg,GA,AA,Cd,Cp] (n (n (n (n z [AJ,FM,Gg,GA,AA,Cp,CZ] z) [AJ,FM,Gg,GA,AA,Cp,DB] z) [AJ,FM,Gg,GA,AA,Cp,EF] (n (n z [AJ,FM,Gg,GA,BJ,CI,EF] z) [AJ,FM,Gg,GA,Cp,CI,EF] z)) [AJ,FM,Gg,GM,Ai,BJ,CI] (n (n (n z [AJ,FM,Gg,GM,AA,BJ,Cp] z) [AJ,FM,Gg,GU,Ai,BJ,CI] z) [AJ,FM,Gg,GU,AA,BJ,Cp] (n z [AJ,FM,Gg,Ai,AA,BJ,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabaaa : t6aaabaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabaab := (n (n (n (n (n z [AJ,FM,Gg,Ai,Bo,BJ,CI] z) [AJ,FM,Gg,Ai,BJ,CI,El] z) [AJ,FM,Gg,AA,AO,BJ,Cp] (n (n z [AJ,FM,Gg,AA,Bo,BJ,Cp] z) [AJ,FM,Gj,GA,Ai,BJ,Cp] z)) [AJ,FM,Gm,GA,Ai,BJ,CI] (n (n (n z [AJ,FM,Gm,GA,AA,BJ,Cp] z) [AJ,FM,Gp,GA,Ai,BJ,CI] z) [AJ,FM,Gp,GA,AA,BJ,Cp] (n (n z [AJ,FM,Gr,GA,Ai,Cp,DB] z) [AJ,FM,Gr,Ai,Bo,BJ,Cp] z))) [AJ,FW,Gg,GA,Ai,BJ,CI] (n (n (n (n z [AJ,FW,Gg,GA,AA,BJ,Cp] z) [AJ,Gg,Gr,GA,Ai,Cp,CZ] z) [AJ,Gg,Gr,Ai,AO,BJ,Cp] (n (n z [AJ,Gg,GA,Ai,BJ,CI,CZ] z) [AJ,Gg,GA,Ai,Cp,CI,CZ] z)) [AJ,Gg,GA,Ai,CI,CZ] (n (n (n z [AJ,Gg,GA,AA,AO,BJ,Cp] z) [AJ,Gg,Ai,AA,AO,BJ,Cp] z) [AJ,Gg,AA,AO,BJ,Cp] (n z [AU,CQ,FM,Gg,GA,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabaab : t6aaabaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabaa := (n t6aaabaaa [AJ,FM,Gg,Ai,AO,BJ,CI] t6aaabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabaa : t6aaabaa.all (blocked 5 t5) = true := by
  simp only [t6aaabaa, ReplayTree.all, n, ht6aaabaaa, ht6aaabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaababa := (n (n (n (n (n z [AU,CQ,Gg,GA,Ai,Cp,CZ] z) [AU,CQ,Gg,Ai,AO,BJ,Cp] z) [AU,FM,Gg,GA,Ai,BJ,CI] (n (n z [AU,FM,Gg,GA,AA,BJ,Cp] z) [Bf,CQ,FM,Gg,GA,Cp,EF] z)) [Bf,CQ,FM,Gg,Ai,BJ,El] (n (n (n z [Bf,CQ,Gg,GA,Ai,Cp,CZ] z) [Bf,CQ,Gg,Ai,AO,BJ,Cp] z) [Bf,FM,Gg,GA,Ai,BJ,CI] (n (n z [Bf,FM,Gg,GA,AA,BJ,Cp] z) [Bq,CQ,FM,Gg,GA,Cp,EF] z))) [Bq,CQ,FM,Gg,Ai,BJ,El] (n (n (n (n z [Bq,CQ,Gg,GA,Ai,Cp,CZ] z) [Bq,CQ,Gg,Ai,AO,BJ,Cp] z) [Bq,FM,Gg,GA,Ai,BJ,CI] (n (n z [Bq,FM,Gg,GA,AA,BJ,Cp] z) [BB,CF,FM,Gg,GA,Cp,EF] z)) [BB,CF,FM,Gg,Ai,BJ,El] (n (n (n z [BB,CF,Gg,GA,Ai,Cp,CZ] z) [BB,CF,Gg,Ai,AO,BJ,Cp] z) [BB,CQ,DI,FM,Gg,El,EF] (n z [BB,CQ,DT,FM,Gg,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaababa : t6aaababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaababb := (n (n (n (n (n z [BB,CQ,DT,Gg,Ai,AO,BF] z) [BB,CQ,DT,GA,Ai,CZ,Dz] z) [BB,CQ,EM,FM,Gg,El,EF] (n (n z [BB,CQ,EM,FM,Bp,BJ,El] z) [BB,CQ,EM,Gg,Gv,Cp,CZ] z)) [BB,CQ,EM,AO,Bp,BJ,Cp] (n (n (n z [BB,CQ,FE,FM,Gg,El,EF] z) [BB,CQ,FL,Gg,GA,Cp,EF] z) [BB,CQ,FL,Gg,Ai,BJ,El] (n (n z [BB,CQ,FM,FX,Gg,El,EF] z) [BB,CQ,FM,Gb,Gg,El,EF] z))) [BB,CQ,FM,Gg,Gk,El,EF] (n (n (n (n z [BB,CQ,FM,Gg,Gp,El,EF] z) [BB,CQ,FM,Gg,Gr,El,EF] z) [BB,CQ,FM,Gg,Gv,Ai,Co] (n (n z [BB,CQ,FM,Gg,Gv,BF,EW] z) [BB,CQ,FM,Gg,Gv,BJ,CP] z)) [BB,CQ,FM,Gg,Gv,Cp,CM] (n (n (n z [BB,CQ,FM,Gg,Gv,Cp,EA] z) [BB,CQ,FM,Gg,Gv,Cp,EF] z) [BB,CQ,FM,Gg,Gv,Cp,Fw] (n z [BB,CQ,FM,Gg,Gv,Eh,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaababb : t6aaababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabab := (n t6aaababa [BB,CQ,DT,FM,GA,Dz,EF] t6aaababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabab : t6aaabab.all (blocked 5 t5) = true := by
  simp only [t6aaabab, ReplayTree.all, n, ht6aaababa, ht6aaababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaaba := (n t6aaabaa [AU,CQ,FM,Gg,Ai,BJ,El] t6aaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaaba : t6aaaba.all (blocked 5 t5) = true := by
  simp only [t6aaaba, ReplayTree.all, n, ht6aaabaa, ht6aaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabbaa := (n (n (n (n (n z [BB,CQ,FM,Gg,Gx,Cp,EF] z) [BB,CQ,FM,Gg,Gy,Cp,EF] z) [BB,CQ,FM,Gg,Gz,Cp,EF] (n (n z [BB,CQ,FM,Gg,GA,Ai,Co] z) [BB,CQ,FM,Gg,GA,AA,Co] z)) [BB,CQ,FM,Gg,GA,AE,BF] (n (n (n z [BB,CQ,FM,Gg,GA,Co,EF] z) [BB,CQ,FM,Gg,GA,Co,EV] z) [BB,CQ,FM,Gg,GA,Cp,EA] (n (n z [BB,CQ,FM,Gg,GA,Cp,EC] z) [BB,CQ,FM,Gg,GA,Cp,ED] z))) [BB,CQ,FM,Gg,GA,Cp,EE] (n (n (n (n z [BB,CQ,FM,Gg,GA,Cp,EF] z) [BB,CQ,FM,Gg,GA,Cp,EI] z) [BB,CQ,FM,Gg,GA,Cp,EL] (n (n z [BB,CQ,FM,Gg,GA,Cp,EV] z) [BB,CQ,FM,Gg,GA,Cp,EZ] z)) [BB,CQ,FM,Gg,GA,Cp,Fu] (n (n (n z [BB,CQ,FM,Gg,GA,Cr,EF] z) [BB,CQ,FM,Gg,GA,Cs,EF] z) [BB,CQ,FM,Gg,GA,Cw,EF] (n z [BB,CQ,FM,Gg,GA,Cy,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbaa : t6aaabbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabbab := (n (n (n (n (n z [BB,CQ,FM,Gg,GA,Dl,EF] z) [BB,CQ,FM,Gg,GA,Do,EA] z) [BB,CQ,FM,Gg,GA,Eh,EF] (n (n z [BB,CQ,FM,Gg,GA,El,EA] z) [BB,CQ,FM,Gg,GA,El,EF] z)) [BB,CQ,FM,Gg,GB,Cp,EF] (n (n (n z [BB,CQ,FM,Gg,GC,Cp,EF] z) [BB,CQ,FM,Gg,GG,Cp,EF] z) [BB,CQ,FM,Gg,GM,Cp,EF] (n (n z [BB,CQ,FM,Gg,GU,Ai,Co] z) [BB,CQ,FM,Gg,GU,Cp,EA] z))) [BB,CQ,FM,Gg,GU,El,EF] (n (n (n (n z [BB,CQ,FM,Gg,GZ,El,EF] z) [BB,CQ,FM,Gg,Ad,Ai,BF] z) [BB,CQ,FM,Gg,Ad,Cp,EF] (n (n z [BB,CQ,FM,Gg,Ag,BF,Cp] z) [BB,CQ,FM,Gg,Ag,BJ,Cp] z)) [BB,CQ,FM,Gg,Ag,BJ,CI] (n (n (n z [BB,CQ,FM,Gg,Ag,BJ,El] z) [BB,CQ,FM,Gg,Ag,BJ,ET] z) [BB,CQ,FM,Gg,Ag,Cd,Cp] (n z [BB,CQ,FM,Gg,Ag,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbab : t6aaabbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabba := (n t6aaabbaa [BB,CQ,FM,Gg,GA,CP,EF] t6aaabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabba : t6aaabba.all (blocked 5 t5) = true := by
  simp only [t6aaabba, ReplayTree.all, n, ht6aaabbaa, ht6aaabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabbba := (n (n (n (n (n z [BB,CQ,FM,Gg,Ag,Cp,EE] z) [BB,CQ,FM,Gg,Ag,Cp,EF] z) [BB,CQ,FM,Gg,Ah,Cp,EF] (n (n z [BB,CQ,FM,Gg,Ai,AO,Co] z) [BB,CQ,FM,Gg,Ai,Bo,Co] z)) [BB,CQ,FM,Gg,Ai,BF,Eh] (n (n (n z [BB,CQ,FM,Gg,Ai,BF,El] z) [BB,CQ,FM,Gg,Ai,BF,Fs] z) [BB,CQ,FM,Gg,Ai,BG,El] (n (n z [BB,CQ,FM,Gg,Ai,BH,El] z) [BB,CQ,FM,Gg,Ai,BI,El] z))) [BB,CQ,FM,Gg,Ai,BJ,Eh] (n (n (n (n z [BB,CQ,FM,Gg,Ai,BJ,Ei] z) [BB,CQ,FM,Gg,Ai,BJ,Ej] z) [BB,CQ,FM,Gg,Ai,BJ,Ek] (n (n z [BB,CQ,FM,Gg,Ai,BJ,El] z) [BB,CQ,FM,Gg,Ai,BJ,Eo] z)) [BB,CQ,FM,Gg,Ai,BJ,Et] (n (n (n z [BB,CQ,FM,Gg,Ai,BJ,ET] z) [BB,CQ,FM,Gg,Ai,BJ,EU] z) [BB,CQ,FM,Gg,Ai,BJ,Fq] (n z [BB,CQ,FM,Gg,Ai,BK,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbba : t6aaabbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabbbb := (n (n (n (n (n z [BB,CQ,FM,Gg,Ai,BQ,El] z) [BB,CQ,FM,Gg,Ai,Ca,El] z) [BB,CQ,FM,Gg,Ai,Cd,Eh] (n (n z [BB,CQ,FM,Gg,Ai,Co,Ek] z) [BB,CQ,FM,Gg,Ai,Co,El] z)) [BB,CQ,FM,Gg,Ai,Cp,DQ] (n (n (n z [BB,CQ,FM,Gg,Ai,Ct,El] z) [BB,CQ,FM,Gg,Ai,CM,El] z) [BB,CQ,FM,Gg,Ai,CT,El] (n z [BB,CQ,FM,Gg,Ai,CZ,Eh] z))) [BB,CQ,FM,Gg,Ai,Dy,El] (n (n (n (n z [BB,CQ,FM,Gg,Ai,DB,Eh] z) [BB,CQ,FM,Gg,Ai,DB,Ek] z) [BB,CQ,FM,Gg,Ai,DB,El] (n (n z [BB,CQ,FM,Gg,Ai,DQ,El] z) [BB,CQ,FM,Gg,Ai,DS,Eh] z)) [BB,CQ,FM,Gg,Ai,DS,El] (n (n (n z [BB,CQ,FM,Gg,Ai,Eh,EF] z) [BB,CQ,FM,Gg,Ai,El,EA] z) [BB,CQ,FM,Gg,Ai,El,EF] (n z [BB,CQ,FM,Gg,Ai,El,FB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbbb : t6aaabbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aaabbb := (n t6aaabbba [BB,CQ,FM,Gg,Ai,BL,El] t6aaabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabbb : t6aaabbb.all (blocked 5 t5) = true := by
  simp only [t6aaabbb, ReplayTree.all, n, ht6aaabbba, ht6aaabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaabb := (n t6aaabba [BB,CQ,FM,Gg,Ag,Cp,DB] t6aaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaabb : t6aaabb.all (blocked 5 t5) = true := by
  simp only [t6aaabb, ReplayTree.all, n, ht6aaabba, ht6aaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaab := (n t6aaaba [BB,CQ,FM,Gg,Gv,El,EF] t6aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaab : t6aaab.all (blocked 5 t5) = true := by
  simp only [t6aaab, ReplayTree.all, n, ht6aaaba, ht6aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaa := (n t6aaaa [AJ,FM,Gg,GA,Ai,Ca,CI] t6aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaa : t6aaa.all (blocked 5 t5) = true := by
  simp only [t6aaa, ReplayTree.all, n, ht6aaaa, ht6aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabaaaa := (n (n (n (n (n z [BB,CQ,FM,Gg,Al,BJ,El] z) [BB,CQ,FM,Gg,Am,BJ,El] z) [BB,CQ,FM,Gg,Ao,BJ,El] (n (n z [BB,CQ,FM,Gg,Ar,BJ,El] z) [BB,CQ,FM,Gg,Au,El,EF] z)) [BB,CQ,FM,Gg,AA,El,EF] (n (n (n z [BB,CQ,FM,Gg,AE,BJ,El] z) [BB,CQ,FM,Gg,AH,Cp,EF] z) [BB,CQ,FM,Gg,AO,Cp,EA] (n (n z [BB,CQ,FM,Gg,AO,El,EF] z) [BB,CQ,FM,Gg,Bb,BJ,El] z))) [BB,CQ,FM,Gg,Be,BJ,Eh] (n (n (n (n z [BB,CQ,FM,Gg,Be,El,EF] z) [BB,CQ,FM,Gg,Bm,Cp,EF] z) [BB,CQ,FM,Gg,Bo,Cp,EA] (n (n z [BB,CQ,FM,Gg,Bo,Cp,EE] z) [BB,CQ,FM,Gg,Bo,Cp,EF] z)) [BB,CQ,FM,Gg,Bo,El,EF] (n (n (n z [BB,CQ,FM,Gg,Bp,El,EF] z) [BB,CQ,FM,Gg,BF,El,EA] z) [BB,CQ,FM,Gg,BF,El,EF] (n z [BB,CQ,FM,Gg,BJ,Eh,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaaa : t6aabaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaaab := (n (n (n (n (n z [BB,CQ,FM,Gg,BJ,El,EF] z) [BB,CQ,FM,Gg,Cd,El,EF] z) [BB,CQ,FM,Gg,Cl,El,EF] (n (n z [BB,CQ,FM,Gg,Cp,DQ,EF] z) [BB,CQ,FM,Gg,Cp,DR,EA] z)) [BB,CQ,FM,Gg,Cp,DR,EF] (n (n (n z [BB,CQ,FM,Gg,Cp,Eh,EF] z) [BB,CQ,FM,Gg,Cp,El,EA] z) [BB,CQ,FM,Gg,Cp,El,EF] (n (n z [BB,CQ,FM,Gg,Cp,EF,Fz] z) [BB,CQ,FM,Gg,Cv,El,EF] z))) [BB,CQ,FM,Gg,CA,El,EF] (n (n (n (n z [BB,CQ,FM,Gg,CI,El,EF] z) [BB,CQ,FM,Gg,CZ,El,EF] z) [BB,CQ,FM,Gg,Do,El,EF] (n (n z [BB,CQ,FM,Gg,Dz,El,EF] z) [BB,CQ,FM,Gg,DB,El,EF] z)) [BB,CQ,FM,Gg,DQ,El,EF] (n (n (n z [BB,CQ,FM,Gg,DU,El,EF] z) [BB,CQ,FM,Gg,Eh,EF] z) [BB,CQ,FM,Gg,El,El,EF] (n z [BB,CQ,FM,Gg,El,Em,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaab : t6aabaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaaa := (n t6aabaaaa [BB,CQ,FM,Gg,BJ,El,EA] t6aabaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaa : t6aabaaa.all (blocked 5 t5) = true := by
  simp only [t6aabaaa, ReplayTree.all, n, ht6aabaaaa, ht6aabaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabaaba := (n (n (n (n (n z [BB,CQ,FM,Gg,El,Ey,EF] z) [BB,CQ,FM,Gg,El,EA] z) [BB,CQ,FM,Gg,El,EF] (n (n z [BB,CQ,FM,Gg,El,EF,EF] z) [BB,CQ,FM,Gg,El,EF,EG] z)) [BB,CQ,FM,Gg,El,EF,EO] (n (n (n z [BB,CQ,FM,Gg,El,EF,ER] z) [BB,CQ,FM,Gg,El,EF,EW] z) [BB,CQ,FM,Gg,El,EF,EY] (n (n z [BB,CQ,FM,Gg,El,EF,Fa] z) [BB,CQ,FM,Gg,El,EF,Fb] z))) [BB,CQ,FM,Gg,El,EF,Fs] (n (n (n (n z [BB,CQ,FM,Gg,El,EF,Fw] z) [BB,CQ,FM,Gg,El,EF,Fz] z) [BB,CQ,FM,Gg,El,EF,FB] (n (n z [BB,CQ,FM,Gh,GA,Cp,EF] z) [BB,CQ,FM,Gi,Ai,BJ,El] z)) [BB,CQ,FM,Gj,GA,Cp,EF] (n (n (n z [BB,CQ,FM,Gj,Ai,BJ,El] z) [BB,CQ,FM,Gm,GA,Cp,EF] z) [BB,CQ,FM,Gm,Ai,BJ,El] (n z [BB,CQ,FM,Gp,GA,Ai,Co] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaaba : t6aabaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaabb := (n (n (n (n (n z [BB,CQ,FM,Gp,Ag,BJ,Cp] z) [BB,CQ,FM,Gp,Ai,BJ,Eh] z) [BB,CQ,FM,Gp,Ai,DB,El] (n (n z [BB,CQ,FM,Gp,Bo,Cp,EF] z) [BB,CQ,FM,Gr,Ai,DB,El] z)) [BB,CQ,FM,Gr,Bo,Cp,EF] (n (n (n z [BB,CQ,FM,Gv,Ai,Cp,Dy] z) [BB,CQ,FM,Gv,Bm,Cp,EF] z) [BB,CQ,FM,GA,Ai,Co,Dy] (n (n z [BB,CQ,FM,GA,Ai,Co,Dz] z) [BB,CQ,FM,GA,Ai,Cp,Dy] z))) [BB,CQ,FM,GA,Ai,Cp,DA] (n (n (n (n z [BB,CQ,FM,GA,Ai,Cp,DG] z) [BB,CQ,FM,GA,Ai,Ct,Dz] z) [BB,CQ,FM,GA,Ai,Cv,Dy] (n (n z [BB,CQ,FM,GA,Ai,CI,Dy] z) [BB,CQ,FM,GA,Ai,Do,Dy] z)) [BB,CQ,FM,GA,Ai,Dy,El] (n (n (n z [BB,CQ,FM,GA,Ai,Dy,EW] z) [BB,CQ,FM,GA,AA,Cp,Dy] z) [BB,CQ,FM,GA,AE,BJ,Dz] (n z [BB,CQ,FM,GA,Bm,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaabb : t6aabaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabaab := (n t6aabaaba [BB,CQ,FM,Gp,GA,Cp,EA] t6aabaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaab : t6aabaab.all (blocked 5 t5) = true := by
  simp only [t6aabaab, ReplayTree.all, n, ht6aabaaba, ht6aabaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabaa := (n t6aabaaa [BB,CQ,FM,Gg,El,Ev,EF] t6aabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabaa : t6aabaa.all (blocked 5 t5) = true := by
  simp only [t6aabaa, ReplayTree.all, n, ht6aabaaa, ht6aabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aababaa := (n (n (n (n (n z [BB,CQ,FM,GA,Cp,Dy,EA] z) [BB,CQ,FM,GA,Cp,Dy,EF] z) [BB,CQ,FM,GU,Ai,Cp,Dy] (n (n z [BB,CQ,FM,Ag,Bm,BJ,Cp] z) [BB,CQ,FM,Ag,Bo,Cp,DB] z)) [BB,CQ,FM,Ag,Bp,BJ,Cp] (n (n (n z [BB,CQ,FM,Ah,Bp,BJ,Cp] z) [BB,CQ,FM,Ai,AO,Cp,Dy] z) [BB,CQ,FM,Ai,Bm,BF,Cp] (n (n z [BB,CQ,FM,Ai,Bm,BJ,Cp] z) [BB,CQ,FM,Ai,Bm,BJ,CI] z))) [BB,CQ,FM,Ai,Bm,BJ,Eh] (n (n (n (n z [BB,CQ,FM,Ai,Bm,BJ,El] z) [BB,CQ,FM,Ai,Bm,Cd,Cp] z) [BB,CQ,FM,Ai,Bm,Cp,CZ] (n (n z [BB,CQ,FM,Ai,Bm,Cp,DB] z) [BB,CQ,FM,Ai,Bm,Cp,DS] z)) [BB,CQ,FM,Ai,Bm,Cp,EF] (n (n (n z [BB,CQ,FM,Ai,Bm,Cp,FA] z) [BB,CQ,FM,Ai,Bn,BJ,Cp] z) [BB,CQ,FM,Ai,Bo,Co,DB] (n z [BB,CQ,FM,Ai,Bo,Cp,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababaa : t6aababaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababab := (n (n (n (n (n z [BB,CQ,FM,Ai,Bo,Cp,DK] z) [BB,CQ,FM,Ai,Bo,Cp,FB] z) [BB,CQ,FM,Ai,Bo,CI,DB] (n (n z [BB,CQ,FM,Ai,Bo,DB,El] z) [BB,CQ,FM,Ai,Bw,BJ,Cp] z)) [BB,CQ,FM,Ai,Bx,Cp,DB] (n (n (n z [BB,CQ,FM,Ai,Bx,Cp,DK] z) [BB,CQ,FM,Ai,BF,Dy,El] z) [BB,CQ,FM,Ai,BJ,Dy,El] (n (n z [BB,CQ,FM,Ai,Cp,Dy,DR] z) [BB,CQ,FM,Ai,Cp,Dy,El] z))) [BB,CQ,FM,Ai,Cp,Dy,Fy] (n (n (n (n z [BB,CQ,FM,Ai,Cp,DB,Fz] z) [BB,CQ,FM,Ai,Dy,El] z) [BB,CQ,FM,Ai,Dz,DB,El] (n (n z [BB,CQ,FM,Ai,DB,El,Fz] z) [BB,CQ,FM,Ak,Bm,BJ,Cp] z)) [BB,CQ,FM,AA,Bm,BJ,Cp] (n (n (n z [BB,CQ,FM,AA,Bo,Cp,DB] z) [BB,CQ,FM,Be,Bm,BJ,Cp] z) [BB,CQ,FM,Bm,BJ,Cp,EF] (n z [BB,CQ,FM,Bm,BJ,Cp,EW] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababab : t6aababab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababa := (n t6aababaa [BB,CQ,FM,Ai,Bo,Cp,DB] t6aababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababa : t6aababa.all (blocked 5 t5) = true := by
  simp only [t6aababa, ReplayTree.all, n, ht6aababaa, ht6aababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aababba := (n (n (n (n (n z [BB,CQ,FM,Bo,Bp,Cp,EF] z) [BB,CQ,FM,Bo,Cp,DB,EF] z) [BB,CQ,FM,Bo,Cp,EF,FB] (n (n z [BB,CQ,FN,Gg,GA,Cp,EF] z) [BB,CQ,FN,Gg,Ai,BJ,El] z)) [BB,CQ,FP,Gg,GA,Cp,EF] (n (n (n z [BB,CQ,FP,Gg,Ai,BJ,El] z) [BB,CQ,FQ,Gg,GA,Cp,EF] z) [BB,CQ,FQ,Gg,Ai,BJ,El] (n (n z [BB,CQ,FR,Gg,GA,Cp,EF] z) [BB,CQ,FR,Gg,Ai,BJ,El] z))) [BB,CQ,FW,Gg,GA,Cp,EF] (n (n (n (n z [BB,CQ,FW,Gg,Ai,BJ,El] z) [BB,CQ,Gc,Gg,GA,Ai,BF] z) [BB,CQ,Gc,Gg,GA,Cp,EF] (n (n z [BB,CQ,Gc,Gg,Ai,BJ,El] z) [BB,CQ,Gc,GA,Ai,BJ,Dz] z)) [BB,CQ,Ge,Gg,Gv,BJ,Cp] (n (n (n z [BB,CQ,Ge,Gg,GA,Cp,EF] z) [BB,CQ,Ge,Gg,Ai,BJ,El] z) [BB,CQ,Ge,GA,Bp,BJ,Cp] (n z [BB,CQ,Gg,Gv,Ai,Cp,CV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababba : t6aababba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababbb := (n (n (n (n (n z [BB,CQ,Gg,Gv,Ai,Cp,Fh] z) [BB,CQ,Gg,Gv,Ai,CI,CZ] z) [BB,CQ,Gg,Gv,Ai,CZ,Eh] (n (n z [BB,CQ,Gg,Gv,Ak,Cp,CZ] z) [BB,CQ,Gg,Gv,AA,Cp,CZ] z)) [BB,CQ,Gg,Gv,AL,Cp,EF] (n (n (n z [BB,CQ,Gg,Gv,AO,Cp,EF] z) [BB,CQ,Gg,Gv,Be,Cp,CZ] z) [BB,CQ,Gg,Gv,Cp,CZ,EF] (n z [BB,CQ,Gg,Gv,Cp,CZ,EW] z))) [BB,CQ,Gg,Gv,Cp,CZ,Fw] (n (n (n (n z [BB,CQ,Gg,Gx,Ai,Cp,CZ] z) [BB,CQ,Gg,Gy,Ai,Cp,CZ] z) [BB,CQ,Gg,Gz,Ai,Cp,CZ] (n (n z [BB,CQ,Gg,GA,Ag,Cp,CZ] z) [BB,CQ,Gg,GA,Ai,AO,Co] z)) [BB,CQ,Gg,GA,Ai,Co,CZ] (n (n (n z [BB,CQ,Gg,GA,Ai,Co,Dn] z) [BB,CQ,Gg,GA,Ai,Cp,CV] z) [BB,CQ,Gg,GA,Ai,Cp,CW] (n z [BB,CQ,Gg,GA,Ai,Cp,CX] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababbb : t6aababbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aababb := (n t6aababba [BB,CQ,Gg,Gv,Ai,Cp,CZ] t6aababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aababb : t6aababb.all (blocked 5 t5) = true := by
  simp only [t6aababb, ReplayTree.all, n, ht6aababba, ht6aababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabab := (n t6aababa [BB,CQ,FM,Bm,Cp,EF] t6aababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabab : t6aabab.all (blocked 5 t5) = true := by
  simp only [t6aabab, ReplayTree.all, n, ht6aababa, ht6aababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aaba := (n t6aabaa [BB,CQ,FM,GA,Bp,BJ,CP] t6aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aaba : t6aaba.all (blocked 5 t5) = true := by
  simp only [t6aaba, ReplayTree.all, n, ht6aabaa, ht6aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbaaa := (n (n (n (n (n z [BB,CQ,Gg,GA,Ai,Cp,CZ] z) [BB,CQ,Gg,GA,Ai,Cp,Da] z) [BB,CQ,Gg,GA,Ai,Cp,Dh] (n (n z [BB,CQ,Gg,GA,Ai,Cp,Dn] z) [BB,CQ,Gg,GA,Ai,Cp,Dp] z)) [BB,CQ,Gg,GA,Ai,Cp,Dw] (n (n (n z [BB,CQ,Gg,GA,Ai,Cp,Fh] z) [BB,CQ,Gg,GA,Ai,Cq,CZ] z) [BB,CQ,Gg,GA,Ai,Cs,CZ] (n (n z [BB,CQ,Gg,GA,Ai,Cw,CZ] z) [BB,CQ,Gg,GA,Ai,Cy,CZ] z))) [BB,CQ,Gg,GA,Ai,CI,CV] (n (n (n (n z [BB,CQ,Gg,GA,Ai,CI,CZ] z) [BB,CQ,Gg,GA,Ai,CP,CZ] z) [BB,CQ,Gg,GA,Ai,CV,EW] (n (n z [BB,CQ,Gg,GA,Ai,CZ,Dl] z) [BB,CQ,Gg,GA,Ai,CZ,Eh] z)) [BB,CQ,Gg,GA,Aj,Cp,CZ] (n (n (n z [BB,CQ,Gg,GA,Al,Cp,CZ] z) [BB,CQ,Gg,GA,Am,Cp,CZ] z) [BB,CQ,Gg,GA,Ao,Cp,CZ] (n z [BB,CQ,Gg,GA,Ar,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaaa : t6aabbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbaab := (n (n (n (n (n z [BB,CQ,Gg,GA,AA,Cp,CZ] z) [BB,CQ,Gg,GA,AA,CI,CZ] z) [BB,CQ,Gg,GA,AE,Cp,CZ] (n (n z [BB,CQ,Gg,GA,AL,Cp,EF] z) [BB,CQ,Gg,GA,AO,Cp,EA] z)) [BB,CQ,Gg,GA,AO,Cp,EF] (n (n (n z [BB,CQ,Gg,GA,AO,El,EF] z) [BB,CQ,Gg,GA,Bb,Cp,CZ] z) [BB,CQ,Gg,GA,Cp,CV,EA] (n (n z [BB,CQ,Gg,GA,Cp,CV,EF] z) [BB,CQ,Gg,GA,Cp,CZ,EA] z))) [BB,CQ,Gg,GA,Cp,CZ,EF] (n (n (n (n z [BB,CQ,Gg,GA,Cp,CZ,ER] z) [BB,CQ,Gg,GA,Cp,EF,Fj] z) [BB,CQ,Gg,GA,CI,CZ,EF] (n (n z [BB,CQ,Gg,GA,CZ,El,EF] z) [BB,CQ,Gg,GB,Ai,Cp,CZ] z)) [BB,CQ,Gg,GC,Ai,Cp,CZ] (n (n (n z [BB,CQ,Gg,GD,Ai,Cp,CZ] z) [BB,CQ,Gg,GE,Ai,Cp,CZ] z) [BB,CQ,Gg,GG,Ai,Cp,CZ] (n z [BB,CQ,Gg,GM,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaab : t6aabbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbaa := (n t6aabbaaa [BB,CQ,Gg,GA,AA,Cp,CV] t6aabbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaa : t6aabbaa.all (blocked 5 t5) = true := by
  simp only [t6aabbaa, ReplayTree.all, n, ht6aabbaaa, ht6aabbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbaba := (n (n (n (n (n z [BB,CQ,Gg,GU,Ai,Cp,CV] z) [BB,CQ,Gg,GU,Ai,Cp,CZ] z) [BB,CQ,Gg,GU,Ai,CI,CZ] (n (n z [BB,CQ,Gg,GU,AA,Cp,CZ] z) [BB,CQ,Gg,GU,AO,Cp,EF] z)) [BB,CQ,Gg,GZ,AO,Cp,EF] (n (n (n z [BB,CQ,Gg,Ad,Ai,Cp,CZ] z) [BB,CQ,Gg,Ag,Ai,Cp,CZ] z) [BB,CQ,Gg,Ag,AO,BJ,Cp] (n (n z [BB,CQ,Gg,Ag,Bc,BJ,Cp] z) [BB,CQ,Gg,Ag,Bo,Cp,CZ] z))) [BB,CQ,Gg,Ag,BJ,Cp,CZ] (n (n (n (n z [BB,CQ,Gg,Ag,Cp,CZ] z) [BB,CQ,Gg,Ah,Ai,Cp,CZ] z) [BB,CQ,Gg,Ai,AH,Cp,CZ] (n (n z [BB,CQ,Gg,Ai,AK,BJ,Cp] z) [BB,CQ,Gg,Ai,AL,BF,Cp] z)) [BB,CQ,Gg,Ai,AL,BJ,Cp] (n (n (n z [BB,CQ,Gg,Ai,AL,BJ,CI] z) [BB,CQ,Gg,Ai,AL,BJ,Eh] z) [BB,CQ,Gg,Ai,AL,BJ,El] (n z [BB,CQ,Gg,Ai,AL,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbaba : t6aabbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbabb := (n (n (n (n (n z [BB,CQ,Gg,Ai,AL,Cp,DB] z) [BB,CQ,Gg,Ai,AL,Cp,DS] z) [BB,CQ,Gg,Ai,AL,Cp,EF] (n (n z [BB,CQ,Gg,Ai,AL,Cp,Fh] z) [BB,CQ,Gg,Ai,AM,BJ,Cp] z)) [BB,CQ,Gg,Ai,AN,BJ,Cp] (n (n (n z [BB,CQ,Gg,Ai,AO,BF,Cp] z) [BB,CQ,Gg,Ai,AO,BF,Cv] z) [BB,CQ,Gg,Ai,AO,BF,CI] (n z [BB,CQ,Gg,Ai,AO,BF,Do] z))) [BB,CQ,Gg,Ai,AO,BF,El] (n (n (n (n z [BB,CQ,Gg,Ai,AO,BF,EW] z) [BB,CQ,Gg,Ai,AO,BF,Fs] z) [BB,CQ,Gg,Ai,AO,BG,Cp] (n (n z [BB,CQ,Gg,Ai,AO,BH,Cp] z) [BB,CQ,Gg,Ai,AO,BI,Cp] z)) [BB,CQ,Gg,Ai,AO,BJ,Co] (n (n (n z [BB,CQ,Gg,Ai,AO,BJ,Cp] z) [BB,CQ,Gg,Ai,AO,BJ,Cq] z) [BB,CQ,Gg,Ai,AO,BJ,Cr] (n z [BB,CQ,Gg,Ai,AO,BJ,Cs] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbabb : t6aabbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbab := (n t6aabbaba [BB,CQ,Gg,Ai,AL,Cp,CZ] t6aabbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbab : t6aabbab.all (blocked 5 t5) = true := by
  simp only [t6aabbab, ReplayTree.all, n, ht6aabbaba, ht6aabbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabba := (n t6aabbaa [BB,CQ,Gg,GP,Ai,Cp,CZ] t6aabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabba : t6aabba.all (blocked 5 t5) = true := by
  simp only [t6aabba, ReplayTree.all, n, ht6aabbaa, ht6aabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbbaa := (n (n (n (n (n z [BB,CQ,Gg,Ai,AO,BJ,Cy] z) [BB,CQ,Gg,Ai,AO,BJ,CI] z) [BB,CQ,Gg,Ai,AO,BJ,CP] (n (n z [BB,CQ,Gg,Ai,AO,BJ,Dl] z) [BB,CQ,Gg,Ai,AO,BJ,Eh] z)) [BB,CQ,Gg,Ai,AO,BJ,El] (n (n (n z [BB,CQ,Gg,Ai,AO,BJ,Ey] z) [BB,CQ,Gg,Ai,AO,BK,Cp] z) [BB,CQ,Gg,Ai,AO,BL,Cp] (n (n z [BB,CQ,Gg,Ai,AO,BN,Cp] z) [BB,CQ,Gg,Ai,AO,BO,Cp] z))) [BB,CQ,Gg,Ai,AO,BQ,Cp] (n (n (n (n z [BB,CQ,Gg,Ai,AO,BW,Cp] z) [BB,CQ,Gg,Ai,AO,Ca,Cp] z) [BB,CQ,Gg,Ai,AO,Cd,Cp] (n (n z [BB,CQ,Gg,Ai,AO,Cd,CI] z) [BB,CQ,Gg,Ai,AO,Co] z)) [BB,CQ,Gg,Ai,AO,Co,Cp] (n (n (n z [BB,CQ,Gg,Ai,AO,Co,DB] z) [BB,CQ,Gg,Ai,AO,Cp,Ct] z) [BB,CQ,Gg,Ai,AO,Cp,CM] (n z [BB,CQ,Gg,Ai,AO,Cp,CT] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbaa : t6aabbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbbab := (n (n (n (n (n z [BB,CQ,Gg,Ai,AO,Cp,CZ] z) [BB,CQ,Gg,Ai,AO,Cp,Dk] z) [BB,CQ,Gg,Ai,AO,Cp,Dy] (n (n z [BB,CQ,Gg,Ai,AO,Cp,DB] z) [BB,CQ,Gg,Ai,AO,Cp,DD] z)) [BB,CQ,Gg,Ai,AO,Cp,DK] (n (n (n z [BB,CQ,Gg,Ai,AO,Cp,DS] z) [BB,CQ,Gg,Ai,AO,Cp,EA] z) [BB,CQ,Gg,Ai,AO,Cp,EF] (n (n z [BB,CQ,Gg,Ai,AO,Cp,EO] z) [BB,CQ,Gg,Ai,AO,Cp,Fw] z))) [BB,CQ,Gg,Ai,AO,Cp,FB] (n (n (n (n z [BB,CQ,Gg,Ai,AO,CI,CZ] z) [BB,CQ,Gg,Ai,AO,CI,DB] z) [BB,CQ,Gg,Ai,AO,DB,El] (n (n z [BB,CQ,Gg,Ai,AO,El,EF] z) [BB,CQ,Gg,Ai,AP,BJ,Cp] z)) [BB,CQ,Gg,Ai,AT,BJ,Cp] (n (n (n z [BB,CQ,Gg,Ai,AZ,Cp,CZ] z) [BB,CQ,Gg,Ai,Ba,BJ,Cp] z) [BB,CQ,Gg,Ai,Bc,BJ,Cp] (n z [BB,CQ,Gg,Ai,Bd,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbab : t6aabbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbba := (n t6aabbbaa [BB,CQ,Gg,Ai,AO,Cp,CV] t6aabbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbba : t6aabbba.all (blocked 5 t5) = true := by
  simp only [t6aabbba, ReplayTree.all, n, ht6aabbbaa, ht6aabbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbbba := (n (n (n (n (n z [BB,CQ,Gg,Ai,Bo,Cp,CV] z) [BB,CQ,Gg,Ai,Bo,Cp,CZ] z) [BB,CQ,Gg,Ai,Bo,CI,CZ] (n (n z [BB,CQ,Gg,Ai,Bs,Cp,CZ] z) [BB,CQ,Gg,Ai,Bx,Cp,CZ] z)) [BB,CQ,Gg,Ai,BF,Cp,Fg] (n (n (n z [BB,CQ,Gg,Ai,BF,CV,El] z) [BB,CQ,Gg,Ai,BF,CZ,El] z) [BB,CQ,Gg,Ai,BJ,Cp,Fg] (n (n z [BB,CQ,Gg,Ai,BJ,CV,El] z) [BB,CQ,Gg,Ai,BJ,CZ,Eh] z))) [BB,CQ,Gg,Ai,BJ,CZ,El] (n (n (n (n z [BB,CQ,Gg,Ai,BJ,El,Fj] z) [BB,CQ,Gg,Ai,Cd,CZ,El] z) [BB,CQ,Gg,Ai,Cl,CZ,El] (n (n z [BB,CQ,Gg,Ai,Cp,CV,DR] z) [BB,CQ,Gg,Ai,Cp,CV,El] z)) [BB,CQ,Gg,Ai,Cp,CV,Fg] (n (n (n z [BB,CQ,Gg,Ai,Cp,CZ,DR] z) [BB,CQ,Gg,Ai,Cp,CZ,Eh] z) [BB,CQ,Gg,Ai,Cp,CZ,El] (n z [BB,CQ,Gg,Ai,Cp,CZ,Ev] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbba : t6aabbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbbbb := (n (n (n (n (n z [BB,CQ,Gg,Ai,Cp,CZ,Fz] z) [BB,CQ,Gg,Ai,Cv,CZ,El] z) [BB,CQ,Gg,Ai,CA,CZ,El] (n (n z [BB,CQ,Gg,Ai,CI,CZ,El] z) [BB,CQ,Gg,Ai,CZ,Dz,El] z)) [BB,CQ,Gg,Ai,CZ,DB,El] (n (n (n z [BB,CQ,Gg,Ai,CZ,Eh] z) [BB,CQ,Gg,Ai,CZ,El,EF] z) [BB,CQ,Gg,Ai,CZ,El,EW] (n z [BB,CQ,Gg,Aj,AO,BJ,Cp] z))) [BB,CQ,Gg,Ak,AO,Cp,EF] (n (n (n (n z [BB,CQ,Gg,Am,AO,BJ,Cp] z) [BB,CQ,Gg,Ao,AO,BJ,Cp] z) [BB,CQ,Gg,Ar,AO,BJ,Cp] (n (n z [BB,CQ,Gg,Au,AO,Cp,EF] z) [BB,CQ,Gg,AA,AL,BJ,Cp] z)) [BB,CQ,Gg,AA,AO,BF,Cp] (n (n (n z [BB,CQ,Gg,AA,AO,BJ,Cp] z) [BB,CQ,Gg,AA,AO,BJ,CI] z) [BB,CQ,Gg,AA,AO,BJ,El] (n z [BB,CQ,Gg,AA,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbbb : t6aabbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6aabbbb := (n t6aabbbba [BB,CQ,Gg,Ai,Cp,CZ,Fs] t6aabbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbbb : t6aabbbb.all (blocked 5 t5) = true := by
  simp only [t6aabbbb, ReplayTree.all, n, ht6aabbbba, ht6aabbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabbb := (n t6aabbba [BB,CQ,Gg,Ai,Bm,Cp,CZ] t6aabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabbb : t6aabbb.all (blocked 5 t5) = true := by
  simp only [t6aabbb, ReplayTree.all, n, ht6aabbba, ht6aabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aabb := (n t6aabba [BB,CQ,Gg,Ai,AO,BJ,Cw] t6aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aabb : t6aabb.all (blocked 5 t5) = true := by
  simp only [t6aabb, ReplayTree.all, n, ht6aabba, ht6aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aab := (n t6aaba [BB,CQ,Gg,GA,Ai,Cp,CY] t6aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aab : t6aab.all (blocked 5 t5) = true := by
  simp only [t6aab, ReplayTree.all, n, ht6aaba, ht6aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aa := (n t6aaa [BB,CQ,FM,Gg,Ak,El,EF] t6aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aa : t6aa.all (blocked 5 t5) = true := by
  simp only [t6aa, ReplayTree.all, n, ht6aaa, ht6aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaaaaa := (n (n (n (n (n z [BB,CQ,Gg,AA,AO,Cp,DB] z) [BB,CQ,Gg,AA,AO,Cp,EF] z) [BB,CQ,Gg,AA,Bo,Cp,CZ] (n (n z [BB,CQ,Gg,AE,AO,BJ,Cp] z) [BB,CQ,Gg,AL,BJ,Cp,EW] z)) [BB,CQ,Gg,AO,Bb,BJ,Cp] (n (n (n z [BB,CQ,Gg,AO,Bo,Cp,EF] z) [BB,CQ,Gg,AO,Bp,Cp,EF] z) [BB,CQ,Gg,AO,BF,Cp,EA] (n (n z [BB,CQ,Gg,AO,BJ,Cp,EA] z) [BB,CQ,Gg,AO,BJ,El,EF] z))) [BB,CQ,Gg,AO,Cp,El,EF] (n (n (n (n z [BB,CQ,Gg,AO,Cp,EA] z) [BB,CQ,Gg,AO,Cp,EF,EW] z) [BB,CQ,Gg,AO,El,EF] (n (n z [BB,CQ,Gg,Bo,Cp,CZ,EF] z) [BB,CQ,Gg,BJ,CZ,El,EF] z)) [BB,CQ,Gg,Cp,CZ,El,EF] (n (n (n z [BB,CQ,Gg,CZ,El,EF] z) [BB,CQ,Gh,GA,Ai,Cp,CZ] z) [BB,CQ,Gi,Ai,AO,BJ,Cp] (n z [BB,CQ,Gj,GA,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaaa : t6abaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaaab := (n (n (n (n (n z [BB,CQ,Gk,GA,Ai,BJ,Dl] z) [BB,CQ,Gk,GA,Bb,BJ,Cp] z) [BB,CQ,Gm,GA,Ai,Cp,CZ] (n (n z [BB,CQ,Gm,Ai,AO,BJ,Cp] z) [BB,CQ,Gp,GA,Ai,Cp,CV] z)) [BB,CQ,Gp,Ai,AL,BJ,Cp] (n (n (n z [BB,CQ,Gp,Ai,AO,Cp,CZ] z) [BB,CQ,Gp,Ai,AO,Cp,DB] z) [BB,CQ,Gp,Ai,Bo,Cp,CZ] (n (n z [BB,CQ,Gr,Ai,AO,Cp,DB] z) [BB,CQ,Gr,Ai,Bo,Cp,CZ] z))) [BB,CQ,Gv,Ai,Bm,Cp,CZ] (n (n (n (n z [BB,CQ,GA,Ai,AO,Cp,Dy] z) [BB,CQ,GA,Ai,Bm,Cp,CZ] z) [BB,CQ,GA,Ai,Cp,CV,Dy] (n (n z [BB,CQ,GA,Ai,Cp,CZ,Dy] z) [BB,CQ,Ai,AL,Bm,BJ,Cp] z)) [BB,CQ,Ai,AO,Bm,BJ,Cp] (n (n (n z [BB,CQ,Ai,AO,Bo,Cp,DB] z) [BB,CQ,Ai,AO,BF,Cp,Dy] z) [BB,CQ,Ai,AO,BJ,Cp,Dy] (n z [BB,CQ,Ai,AO,Cp,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaab : t6abaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaaa := (n t6abaaaaa [BB,CQ,Gj,Ai,AO,BJ,Cp] t6abaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaa : t6abaaaa.all (blocked 5 t5) = true := by
  simp only [t6abaaaa, ReplayTree.all, n, ht6abaaaaa, ht6abaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaaaba := (n (n (n (n (n z [BB,CQ,Ai,Bm,BJ,Cp,CZ] z) [BB,CQ,Ai,Bm,Cp,CZ] z) [BB,CQ,Ai,Bo,Bp,Cp,CZ] (n (n z [BB,CQ,Ai,Bo,Cp,CZ,DB] z) [BB,Db,FM,Gg,GA,Cp,EF] z)) [BB,Db,FM,Gg,Ai,BJ,El] (n (n (n z [BB,Db,Gg,GA,Ai,Cp,CZ] z) [BB,Dm,FM,Gg,GA,Cp,EF] z) [BB,Dm,FM,Gg,Ai,BJ,El] (n (n z [BB,Dm,Gg,Ai,AO,BJ,Cp] z) [BB,DI,Gg,GA,Ai,CI,CZ] z))) [BB,DI,Gg,GA,AA,Cp,CZ] (n (n (n (n z [BB,DI,Gg,Ai,AO,BJ,CI] z) [BB,DI,Gg,AA,AO,BJ,Cp] z) [BB,DT,FM,Gg,GA,AA,BF] (n (n z [BB,DT,Gg,GA,Ai,CI,CZ] z) [BB,DT,Gg,AA,AO,BJ,Cp] z)) [BB,EB,FM,Gg,GA,Ai,BF] (n (n (n z [BB,EB,FM,Gg,GA,Cp,EF] z) [BB,EB,FM,Gg,Ai,BJ,El] z) [BB,EB,Gg,GA,Ai,Cp,CZ] (n z [BB,EB,Gg,Ai,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaaba : t6abaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaabb := (n (n (n (n (n z [BB,EM,Gg,GA,Ai,CI,CZ] z) [BB,EM,Gg,AA,AO,BJ,Cp] z) [BB,Ft,FM,Gg,Gv,BJ,Cp] (n (n z [BB,Ft,FM,Gg,GA,Cp,EF] z) [BB,Ft,FM,Gg,Ai,BJ,El] z)) [BB,Ft,Gg,GA,Ai,Cp,CZ] (n (n (n z [BB,Ft,Gg,Ai,AO,BJ,Cp] z) [BB,FE,Gg,GA,Ai,CI,CZ] z) [BB,FE,Gg,AA,AO,BJ,Cp] (n (n z [BB,FE,Gk,GA,Ai,BJ,CI] z) [BB,FE,Gk,GA,AA,BJ,Cp] z))) [BB,FL,Gg,GA,Ai,BJ,CI] (n (n (n (n z [BB,FL,Gg,GA,AA,BJ,Cp] z) [BB,FM,FV,Gg,GA,Cp,EF] z) [BB,FM,FV,Gg,Ai,BJ,El] (n (n z [BB,FM,Gg,Gv,GX,Cp,EF] z) [BB,FM,Gg,Gv,Ai,BF,CI] z)) [BB,FM,Gg,Gv,Ai,BJ,CI] (n (n (n z [BB,FM,Gg,Gv,Ai,BJ,Ew] z) [BB,FM,Gg,Gv,Ai,Cd,CI] z) [BB,FM,Gg,Gv,Ai,CI,CZ] (n z [BB,FM,Gg,Gv,Ai,CI,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaabb : t6abaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaab := (n t6abaaaba [BB,EM,FM,Gg,Gv,BJ,CI] t6abaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaab : t6abaaab.all (blocked 5 t5) = true := by
  simp only [t6abaaab, ReplayTree.all, n, ht6abaaaba, ht6abaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaaa := (n t6abaaaa [BB,CQ,Ai,AO,Cp,Dz,DB] t6abaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaa : t6abaaa.all (blocked 5 t5) = true := by
  simp only [t6abaaa, ReplayTree.all, n, ht6abaaaa, ht6abaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaabaa := (n (n (n (n (n z [BB,FM,Gg,Gv,Ak,BJ,CI] z) [BB,FM,Gg,Gv,AA,BF,Cp] z) [BB,FM,Gg,Gv,AA,BJ,Cp] (n (n z [BB,FM,Gg,Gv,AA,BJ,CI] z) [BB,FM,Gg,Gv,AA,BJ,Eh] z)) [BB,FM,Gg,Gv,AA,BJ,El] (n (n (n z [BB,FM,Gg,Gv,AA,Cd,Cp] z) [BB,FM,Gg,Gv,AA,Cp,CZ] z) [BB,FM,Gg,Gv,AA,Cp,DB] (n (n z [BB,FM,Gg,Gv,AA,Cp,DS] z) [BB,FM,Gg,Gv,AA,Cp,EF] z))) [BB,FM,Gg,Gv,Be,BJ,CI] (n (n (n (n z [BB,FM,Gg,Gv,BJ,Cp,Fe] z) [BB,FM,Gg,Gv,BJ,CI,EF] z) [BB,FM,Gg,Gv,BJ,CI,EW] (n (n z [BB,FM,Gg,Gv,BJ,CI,Fe] z) [BB,FM,Gg,Gv,Cp,CI,EF] z)) [BB,FM,Gg,Gx,Ai,BJ,CI] (n (n (n z [BB,FM,Gg,Gx,AA,BJ,Cp] z) [BB,FM,Gg,Gy,Ai,BJ,CI] z) [BB,FM,Gg,Gy,AA,BJ,Cp] (n z [BB,FM,Gg,Gz,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabaa : t6abaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaabab := (n (n (n (n (n z [BB,FM,Gg,GA,GX,Cp,EF] z) [BB,FM,Gg,GA,Ag,BJ,CI] z) [BB,FM,Gg,GA,Ai,AA,Co] (n (n z [BB,FM,Gg,GA,Ai,BF,CI] z) [BB,FM,Gg,GA,Ai,BF,Fe] z)) [BB,FM,Gg,GA,Ai,BG,CI] (n (n (n z [BB,FM,Gg,GA,Ai,BH,CI] z) [BB,FM,Gg,GA,Ai,BI,CI] z) [BB,FM,Gg,GA,Ai,BJ,CG] (n (n z [BB,FM,Gg,GA,Ai,BJ,CH] z) [BB,FM,Gg,GA,Ai,BJ,CI] z))) [BB,FM,Gg,GA,Ai,BJ,CS] (n (n (n (n z [BB,FM,Gg,GA,Ai,BJ,Dr] z) [BB,FM,Gg,GA,Ai,BJ,Ew] z) [BB,FM,Gg,GA,Ai,BL,CI] (n (n z [BB,FM,Gg,GA,Ai,BN,CI] z) [BB,FM,Gg,GA,Ai,BO,CI] z)) [BB,FM,Gg,GA,Ai,BP,CI] (n (n (n z [BB,FM,Gg,GA,Ai,BQ,CI] z) [BB,FM,Gg,GA,Ai,BR,CI] z) [BB,FM,Gg,GA,Ai,BW,CI] (n z [BB,FM,Gg,GA,Ai,Ca,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabab : t6abaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaaba := (n t6abaabaa [BB,FM,Gg,Gz,AA,BJ,Cp] t6abaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaaba : t6abaaba.all (blocked 5 t5) = true := by
  simp only [t6abaaba, ReplayTree.all, n, ht6abaabaa, ht6abaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaabba := (n (n (n (n (n z [BB,FM,Gg,GA,Ai,Co,CG] z) [BB,FM,Gg,GA,Ai,Co,CI] z) [BB,FM,Gg,GA,Ai,Ct,CI] (n (n z [BB,FM,Gg,GA,Ai,CG,DB] z) [BB,FM,Gg,GA,Ai,CI,CM] z)) [BB,FM,Gg,GA,Ai,CI,CT] (n (n (n z [BB,FM,Gg,GA,Ai,CI,CV] z) [BB,FM,Gg,GA,Ai,CI,CZ] z) [BB,FM,Gg,GA,Ai,CI,Dk] (n (n z [BB,FM,Gg,GA,Ai,CI,Dy] z) [BB,FM,Gg,GA,Ai,CI,DB] z))) [BB,FM,Gg,GA,Ai,CI,DD] (n (n (n (n z [BB,FM,Gg,GA,Ai,CI,DK] z) [BB,FM,Gg,GA,Ai,CI,DS] z) [BB,FM,Gg,GA,Aj,BJ,CI] (n (n z [BB,FM,Gg,GA,Al,BJ,CI] z) [BB,FM,Gg,GA,Am,BJ,CI] z)) [BB,FM,Gg,GA,Ao,BJ,CI] (n (n (n z [BB,FM,Gg,GA,Ar,BJ,CI] z) [BB,FM,Gg,GA,Ax,BJ,Cp] z) [BB,FM,Gg,GA,Az,BJ,Cp] (n z [BB,FM,Gg,GA,AA,BF,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabba : t6abaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaabbb := (n (n (n (n (n z [BB,FM,Gg,GA,AA,BF,CI] z) [BB,FM,Gg,GA,AA,BF,Do] z) [BB,FM,Gg,GA,AA,BF,El] (n (n z [BB,FM,Gg,GA,AA,BF,EW] z) [BB,FM,Gg,GA,AA,BF,Fe] z)) [BB,FM,Gg,GA,AA,BG,Cp] (n (n (n z [BB,FM,Gg,GA,AA,BH,Cp] z) [BB,FM,Gg,GA,AA,BI,Cp] z) [BB,FM,Gg,GA,AA,BJ,Co] (n z [BB,FM,Gg,GA,AA,BJ,Cp] z))) [BB,FM,Gg,GA,AA,BJ,Cq] (n (n (n (n z [BB,FM,Gg,GA,AA,BJ,Cr] z) [BB,FM,Gg,GA,AA,BJ,Cs] z) [BB,FM,Gg,GA,AA,BJ,Cw] (n (n z [BB,FM,Gg,GA,AA,BJ,Cy] z) [BB,FM,Gg,GA,AA,BJ,CI] z)) [BB,FM,Gg,GA,AA,BJ,CP] (n (n (n z [BB,FM,Gg,GA,AA,BJ,Dl] z) [BB,FM,Gg,GA,AA,BJ,Eh] z) [BB,FM,Gg,GA,AA,BJ,El] (n z [BB,FM,Gg,GA,AA,BJ,Ey] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabbb : t6abaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abaabb := (n t6abaabba [BB,FM,Gg,GA,AA,BF,Cv] t6abaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaabb : t6abaabb.all (blocked 5 t5) = true := by
  simp only [t6abaabb, ReplayTree.all, n, ht6abaabba, ht6abaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaab := (n t6abaaba [BB,FM,Gg,GA,Ai,Cd,CI] t6abaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaab : t6abaab.all (blocked 5 t5) = true := by
  simp only [t6abaab, ReplayTree.all, n, ht6abaaba, ht6abaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abaa := (n t6abaaa [BB,FM,Gg,Gv,Ai,CI,DS] t6abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abaa : t6abaa.all (blocked 5 t5) = true := by
  simp only [t6abaa, ReplayTree.all, n, ht6abaaa, ht6abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababaaa := (n (n (n (n (n z [BB,FM,Gg,GA,AA,BL,Cp] z) [BB,FM,Gg,GA,AA,BN,Cp] z) [BB,FM,Gg,GA,AA,BO,Cp] (n (n z [BB,FM,Gg,GA,AA,BQ,Cp] z) [BB,FM,Gg,GA,AA,BW,Cp] z)) [BB,FM,Gg,GA,AA,Ca,Cp] (n (n (n z [BB,FM,Gg,GA,AA,Cd,Cp] z) [BB,FM,Gg,GA,AA,Cd,CI] z) [BB,FM,Gg,GA,AA,Co] (n (n z [BB,FM,Gg,GA,AA,Co,Cp] z) [BB,FM,Gg,GA,AA,Co,DB] z))) [BB,FM,Gg,GA,AA,Cp,Ct] (n (n (n (n z [BB,FM,Gg,GA,AA,Cp,CM] z) [BB,FM,Gg,GA,AA,Cp,CT] z) [BB,FM,Gg,GA,AA,Cp,CV] (n (n z [BB,FM,Gg,GA,AA,Cp,CZ] z) [BB,FM,Gg,GA,AA,Cp,Dk] z)) [BB,FM,Gg,GA,AA,Cp,Dy] (n (n (n z [BB,FM,Gg,GA,AA,Cp,DB] z) [BB,FM,Gg,GA,AA,Cp,DD] z) [BB,FM,Gg,GA,AA,Cp,DK] (n z [BB,FM,Gg,GA,AA,Cp,DS] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababaaa : t6ababaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababaab := (n (n (n (n (n z [BB,FM,Gg,GA,AA,Cp,EF] z) [BB,FM,Gg,GA,AA,Cp,EO] z) [BB,FM,Gg,GA,AA,Cp,Fw] (n (n z [BB,FM,Gg,GA,AA,Cp,FB] z) [BB,FM,Gg,GA,AA,CI,CZ] z)) [BB,FM,Gg,GA,AA,CI,DB] (n (n (n z [BB,FM,Gg,GA,AA,DB,El] z) [BB,FM,Gg,GA,AA,El,EF] z) [BB,FM,Gg,GA,AE,BJ,CI] (n (n z [BB,FM,Gg,GA,AG,BJ,Cp] z) [BB,FM,Gg,GA,Bb,BJ,CI] z))) [BB,FM,Gg,GA,Bh,BJ,Cp] (n (n (n (n z [BB,FM,Gg,GA,BF,Cp,EP] z) [BB,FM,Gg,GA,BF,CI,EA] z) [BB,FM,Gg,GA,BF,CI,EF] (n (n z [BB,FM,Gg,GA,BJ,Cp,EP] z) [BB,FM,Gg,GA,BJ,CI,EA] z)) [BB,FM,Gg,GA,BJ,CI,EF] (n (n (n z [BB,FM,Gg,GA,BJ,CI,ER] z) [BB,FM,Gg,GA,Cd,CI,EF] z) [BB,FM,Gg,GA,Cg,Cp,EA] (n z [BB,FM,Gg,GA,Cg,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababaab : t6ababaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababaa := (n t6ababaaa [BB,FM,Gg,GA,AA,Cp,EA] t6ababaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababaa : t6ababaa.all (blocked 5 t5) = true := by
  simp only [t6ababaa, ReplayTree.all, n, ht6ababaaa, ht6ababaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abababa := (n (n (n (n (n z [BB,FM,Gg,GA,Cp,CI,EF] z) [BB,FM,Gg,GA,Cp,EA,EP] z) [BB,FM,Gg,GA,Cp,EF,Fe] (n (n z [BB,FM,Gg,GA,Cv,CI,EF] z) [BB,FM,Gg,GA,CA,CI,EF] z)) [BB,FM,Gg,GA,CI,CZ,EF] (n (n (n z [BB,FM,Gg,GA,CI,Do,EF] z) [BB,FM,Gg,GA,CI,Dz,EF] z) [BB,FM,Gg,GA,CI,DB,EF] (n (n z [BB,FM,Gg,GA,CI,DU,EF] z) [BB,FM,Gg,GA,CI,El,EF] z))) [BB,FM,Gg,GB,Ai,BJ,CI] (n (n (n (n z [BB,FM,Gg,GC,Ai,BJ,CI] z) [BB,FM,Gg,GC,AA,BJ,Cp] z) [BB,FM,Gg,GD,Ai,BJ,CI] (n (n z [BB,FM,Gg,GD,AA,BJ,Cp] z) [BB,FM,Gg,GE,Ai,BJ,CI] z)) [BB,FM,Gg,GE,AA,BJ,Cp] (n (n (n z [BB,FM,Gg,GF,AA,BJ,Cp] z) [BB,FM,Gg,GG,Ai,BJ,CI] z) [BB,FM,Gg,GG,AA,BJ,Cp] (n z [BB,FM,Gg,GI,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abababa : t6abababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abababb := (n (n (n (n (n z [BB,FM,Gg,GM,AA,BJ,Cp] z) [BB,FM,Gg,GP,Ai,BJ,CI] z) [BB,FM,Gg,GP,AA,BJ,Cp] (n (n z [BB,FM,Gg,GU,Ai,BF,CI] z) [BB,FM,Gg,GU,Ai,BJ,CI] z)) [BB,FM,Gg,GU,Ai,Cd,CI] (n (n (n z [BB,FM,Gg,GU,Ai,CI,CZ] z) [BB,FM,Gg,GU,Ai,CI,DB] z) [BB,FM,Gg,GU,AA,BF,Cp] (n (n z [BB,FM,Gg,GU,AA,BJ,Cp] z) [BB,FM,Gg,GU,AA,BJ,CI] z))) [BB,FM,Gg,GU,AA,BJ,El] (n (n (n (n z [BB,FM,Gg,GU,AA,Cd,Cp] z) [BB,FM,Gg,GU,AA,Cp,CZ] z) [BB,FM,Gg,GU,AA,Cp,DB] (n (n z [BB,FM,Gg,GU,AA,Cp,EF] z) [BB,FM,Gg,GX,Ai,BJ,Eh] z)) [BB,FM,Gg,GX,Ai,BJ,El] (n (n (n z [BB,FM,Gg,GX,Ai,Cp,DS] z) [BB,FM,Gg,Ad,Ai,BJ,CI] z) [BB,FM,Gg,Ad,AA,BJ,Cp] (n z [BB,FM,Gg,Ag,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abababb : t6abababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababab := (n t6abababa [BB,FM,Gg,GM,Ai,BJ,CI] t6abababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababab : t6ababab.all (blocked 5 t5) = true := by
  simp only [t6ababab, ReplayTree.all, n, ht6abababa, ht6abababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababa := (n t6ababaa [BB,FM,Gg,GA,Cp,CI,EA] t6ababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababa : t6ababa.all (blocked 5 t5) = true := by
  simp only [t6ababa, ReplayTree.all, n, ht6ababaa, ht6ababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababbaa := (n (n (n (n (n z [BB,FM,Gg,Ag,AA,BJ,Cp] z) [BB,FM,Gg,Ag,Bo,BJ,CI] z) [BB,FM,Gg,Ag,BJ,Cp,CI] (n (n z [BB,FM,Gg,Ag,BJ,CI] z) [BB,FM,Gg,Ah,Ai,BJ,CI] z)) [BB,FM,Gg,Ah,AA,BJ,Cp] (n (n (n z [BB,FM,Gg,Ai,AA,BF,El] z) [BB,FM,Gg,Ai,AA,BJ,Eh] z) [BB,FM,Gg,Ai,AA,BJ,El] (n (n z [BB,FM,Gg,Ai,AA,DB,El] z) [BB,FM,Gg,Ai,AA,El,EF] z))) [BB,FM,Gg,Ai,AH,BJ,CI] (n (n (n (n z [BB,FM,Gg,Ai,AL,BJ,CI] z) [BB,FM,Gg,Ai,AO,BF,CI] z) [BB,FM,Gg,Ai,AO,BJ,CI] (n (n z [BB,FM,Gg,Ai,AO,Cd,CI] z) [BB,FM,Gg,Ai,AO,CI,CZ] z)) [BB,FM,Gg,Ai,AO,CI,DB] (n (n (n z [BB,FM,Gg,Ai,AZ,BJ,CI] z) [BB,FM,Gg,Ai,Bm,BJ,CI] z) [BB,FM,Gg,Ai,Bo,BF,CI] (n z [BB,FM,Gg,Ai,Bo,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbaa : t6ababbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababbab := (n (n (n (n (n z [BB,FM,Gg,Ai,Bo,CI,CZ] z) [BB,FM,Gg,Ai,Bo,CI,DB] z) [BB,FM,Gg,Ai,Bs,BJ,CI] (n (n z [BB,FM,Gg,Ai,Bx,BJ,CI] z) [BB,FM,Gg,Ai,BF,Cg,El] z)) [BB,FM,Gg,Ai,BF,CI,DR] (n (n (n z [BB,FM,Gg,Ai,BF,CI,El] z) [BB,FM,Gg,Ai,BJ,Cg,El] z) [BB,FM,Gg,Ai,BJ,CI,DR] (n (n z [BB,FM,Gg,Ai,BJ,CI,Eh] z) [BB,FM,Gg,Ai,BJ,CI,El] z))) [BB,FM,Gg,Ai,BJ,CI,Ev] (n (n (n (n z [BB,FM,Gg,Ai,BJ,CI,Fs] z) [BB,FM,Gg,Ai,BJ,CI,Fz] z) [BB,FM,Gg,Ai,BJ,Eh,Ew] (n (n z [BB,FM,Gg,Ai,BJ,El,Fe] z) [BB,FM,Gg,Ai,Cd,CI,El] z)) [BB,FM,Gg,Ai,Cg,Cp,DR] (n (n (n z [BB,FM,Gg,Ai,CI,CZ,El] z) [BB,FM,Gg,Ai,CI,DB,El] z) [BB,FM,Gg,Ai,CI,El,EF] (n z [BB,FM,Gg,Ak,AA,BJ,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbab : t6ababbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababba := (n t6ababbaa [BB,FM,Gg,Ai,Bo,Cd,CI] t6ababbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababba : t6ababba.all (blocked 5 t5) = true := by
  simp only [t6ababba, ReplayTree.all, n, ht6ababbaa, ht6ababbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababbba := (n (n (n (n (n z [BB,FM,Gg,Ax,Bo,BJ,Cp] z) [BB,FM,Gg,AA,AH,BJ,Cp] z) [BB,FM,Gg,AA,AL,BJ,Cp] (n (n z [BB,FM,Gg,AA,AO,BF,Cp] z) [BB,FM,Gg,AA,AO,BJ,Cp] z)) [BB,FM,Gg,AA,AO,BJ,CI] (n (n (n z [BB,FM,Gg,AA,AO,BJ,El] z) [BB,FM,Gg,AA,AO,Cd,Cp] z) [BB,FM,Gg,AA,AO,Cp,CZ] (n (n z [BB,FM,Gg,AA,AO,Cp,DB] z) [BB,FM,Gg,AA,AO,Cp,EF] z))) [BB,FM,Gg,AA,AZ,BJ,Cp] (n (n (n (n z [BB,FM,Gg,AA,Be,BJ,El] z) [BB,FM,Gg,AA,Bm,BJ,Cp] z) [BB,FM,Gg,AA,Bo,BF,Cp] (n (n z [BB,FM,Gg,AA,Bo,BJ,Cp] z) [BB,FM,Gg,AA,Bo,BJ,CI] z)) [BB,FM,Gg,AA,Bo,BJ,El] (n (n (n z [BB,FM,Gg,AA,Bo,Cd,Cp] z) [BB,FM,Gg,AA,Bo,Cp,CZ] z) [BB,FM,Gg,AA,Bo,Cp,DB] (n z [BB,FM,Gg,AA,Bo,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbba : t6ababbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababbbb := (n (n (n (n (n z [BB,FM,Gg,AA,Bs,BJ,Cp] z) [BB,FM,Gg,AA,Bx,BJ,Cp] z) [BB,FM,Gg,AA,BF,Cp,DR] (n (n z [BB,FM,Gg,AA,BJ,Cp,DR] z) [BB,FM,Gg,AA,BJ,DU,El] z)) [BB,FM,Gg,AA,BJ,El,EF] (n (n (n z [BB,FM,Gg,AA,Cp,El,EF] z) [BB,FM,Gg,AA,El,EF] z) [BB,FM,Gg,Bo,BJ,CI,EF] (n z [BB,FM,Gg,Bo,Cp,CI,EF] z))) [BB,FM,Gg,BJ,CI,El,EF] (n (n (n (n z [BB,FM,Gg,Cp,CI,El,EF] z) [BB,FM,Gg,CI,El,EF] z) [BB,FM,Gh,GA,Ai,BJ,CI] (n (n z [BB,FM,Gh,GA,AA,BJ,Cp] z) [BB,FM,Gi,GA,Ai,BJ,CI] z)) [BB,FM,Gi,GA,AA,BJ,Cp] (n (n (n z [BB,FM,Gj,GA,Ai,BJ,CI] z) [BB,FM,Gj,GA,AA,BJ,Cp] z) [BB,FM,Gm,GA,Ai,BJ,CI] (n z [BB,FM,Gm,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbbb : t6ababbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6ababbb := (n t6ababbba [BB,FM,Gg,AA,Bp,BJ,El] t6ababbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababbb : t6ababbb.all (blocked 5 t5) = true := by
  simp only [t6ababbb, ReplayTree.all, n, ht6ababbba, ht6ababbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ababb := (n t6ababba [BB,FM,Gg,Au,AA,BJ,El] t6ababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ababb : t6ababb.all (blocked 5 t5) = true := by
  simp only [t6ababb, ReplayTree.all, n, ht6ababba, ht6ababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abab := (n t6ababa [BB,FM,Gg,Ag,Ax,BJ,Cp] t6ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abab : t6abab.all (blocked 5 t5) = true := by
  simp only [t6abab, ReplayTree.all, n, ht6ababa, ht6ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6aba := (n t6abaa [BB,FM,Gg,GA,AA,BK,Cp] t6abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6aba : t6aba.all (blocked 5 t5) = true := by
  simp only [t6aba, ReplayTree.all, n, ht6abaa, ht6abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbaaaa := (n (n (n (n (n z [BB,FM,Gp,Gv,AA,BJ,Cp] z) [BB,FM,Gp,GA,Ai,BF,CI] z) [BB,FM,Gp,GA,Ai,BJ,CI] (n (n z [BB,FM,Gp,GA,Ai,Cd,CI] z) [BB,FM,Gp,GA,Ai,CI,CZ] z)) [BB,FM,Gp,GA,Ai,CI,DB] (n (n (n z [BB,FM,Gp,GA,Ai,CI,DK] z) [BB,FM,Gp,GA,AA,BF,Cp] z) [BB,FM,Gp,GA,AA,BJ,Cp] (n (n z [BB,FM,Gp,GA,AA,BJ,CI] z) [BB,FM,Gp,GA,AA,Cd,Cp] z))) [BB,FM,Gp,GA,AA,Cp,CZ] (n (n (n (n z [BB,FM,Gp,GA,AA,Cp,DB] z) [BB,FM,Gp,GA,AA,Cp,DK] z) [BB,FM,Gp,GA,AA,Cp,EF] (n (n z [BB,FM,Gp,GU,Ai,BJ,CI] z) [BB,FM,Gp,GU,AA,BJ,Cp] z)) [BB,FM,Gp,Ai,AO,BJ,CI] (n (n (n z [BB,FM,Gp,Ai,Bo,BJ,CI] z) [BB,FM,Gp,Ai,Bx,BJ,CI] z) [BB,FM,Gp,Ai,BJ,CI,El] (n z [BB,FM,Gp,AA,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaaa : t6abbaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaaab := (n (n (n (n (n z [BB,FM,Gp,AA,Bx,BJ,Cp] z) [BB,FM,Gr,GA,Ai,CI,DB] z) [BB,FM,Gr,GA,AA,Cp,DB] (n (n z [BB,FM,Gr,Ai,Bo,BJ,CI] z) [BB,FM,Gr,AA,Bo,BJ,Cp] z)) [BB,FM,Gv,Ai,Bm,BJ,CI] (n (n (n z [BB,FM,Gv,AA,Bm,BJ,Cp] z) [BB,FM,GA,Ai,AA,Cp,Dy] z) [BB,FM,GA,Ai,Bm,BJ,CI] (n (n z [BB,FM,GA,Ai,Bo,CI,DB] z) [BB,FM,GA,Ai,BF,CI,Dy] z))) [BB,FM,GA,Ai,BJ,CI,Dy] (n (n (n (n z [BB,FM,GA,Ai,Cg,Cp,Dy] z) [BB,FM,GA,Ai,Cp,CI,Dy] z) [BB,FM,GA,Ai,CI,Dy] (n (n z [BB,FM,GA,Ai,CI,Dz,DB] z) [BB,FM,GA,Ai,CI,DB,DM] z)) [BB,FM,GA,AA,Bm,BJ,Cp] (n (n (n z [BB,FM,GA,AA,Bo,Cp,DB] z) [BB,FM,GA,AA,BF,Cp,Dy] z) [BB,FM,GA,AA,BJ,Cp,Dy] (n z [BB,FM,GA,AA,Cp,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaab : t6abbaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaaa := (n t6abbaaaa [BB,FM,Gp,AA,Bo,BJ,Cp] t6abbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaa : t6abbaaa.all (blocked 5 t5) = true := by
  simp only [t6abbaaa, ReplayTree.all, n, ht6abbaaaa, ht6abbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbaaba := (n (n (n (n (n z [BB,FM,GX,Ai,Bm,BJ,Cp] z) [BB,FM,Ai,AA,Bm,BJ,Cp] z) [BB,FM,Ai,AA,Bo,Cp,DB] (n (n z [BB,FM,Ai,Bm,BJ,Cp,CI] z) [BB,FM,Ai,Bm,BJ,CI] z)) [BB,FM,Ai,Bo,Bp,BJ,CI] (n (n (n z [BB,FM,Ai,Bo,BJ,CI,DB] z) [BB,FM,Ai,Bo,Cp,CI,DB] z) [BB,FM,Ai,Bo,CI,DB] (n (n z [BB,FM,AA,Bm,BJ,Cp] z) [BB,FM,AA,Bo,Bp,BJ,Cp] z))) [BB,FM,AA,Bo,BA,BJ,Cp] (n (n (n (n z [BB,FM,AA,Bo,BJ,Cp,DB] z) [BB,FM,AA,Bo,Cp,DB] z) [BB,FN,Gg,GA,AA,BJ,Cp] (n (n z [BB,FP,Gg,GA,Ai,BJ,CI] z) [BB,FP,Gg,GA,AA,BJ,Cp] z)) [BB,FQ,Gg,GA,Ai,BJ,CI] (n (n (n z [BB,FR,Gg,GA,Ai,BJ,CI] z) [BB,FR,Gg,GA,AA,BJ,Cp] z) [BB,FV,Gg,GA,Ai,Cp,CZ] (n z [BB,FV,Gg,Ai,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaaba : t6abbaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaabb := (n (n (n (n (n z [BB,FW,Gg,GA,Ai,BJ,CI] z) [BB,FW,Gg,GA,AA,BJ,Cp] z) [BB,FX,Gg,GA,Ai,CI,CZ] (n (n z [BB,FX,Gg,GA,AA,Cp,CZ] z) [BB,FX,Gg,Ai,AO,BJ,CI] z)) [BB,FX,Gg,AA,AO,BJ,Cp] (n (n (n z [BB,FX,Gj,GA,Ai,BJ,Cp] z) [BB,Gb,Gg,GA,Ai,CI,CZ] z) [BB,Gb,Gg,GA,AA,Cp,CZ] (n (n z [BB,Gb,Gg,Ai,AO,BJ,CI] z) [BB,Gb,Gg,AA,AO,BJ,Cp] z))) [BB,Gc,Gg,GA,Ai,BJ,CI] (n (n (n (n z [BB,Gc,Gg,GA,AA,BJ,Cp] z) [BB,Ge,Gg,GA,Ai,BJ,CI] z) [BB,Ge,Gg,GA,AA,BJ,Cp] (n (n z [BB,Gg,Gk,GA,Ai,CI,CZ] z) [BB,Gg,Gk,GA,AA,Cp,CZ] z)) [BB,Gg,Gk,Ai,AO,BJ,CI] (n (n (n z [BB,Gg,Gk,AA,AO,BJ,Cp] z) [BB,Gg,Gp,GA,Ai,CI,CZ] z) [BB,Gg,Gp,AA,AO,BJ,Cp] (n z [BB,Gg,Gr,GA,Ai,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaabb : t6abbaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaab := (n t6abbaaba [BB,FV,Gk,GA,Ai,BJ,Cp] t6abbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaab : t6abbaab.all (blocked 5 t5) = true := by
  simp only [t6abbaab, ReplayTree.all, n, ht6abbaaba, ht6abbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbaa := (n t6abbaaa [BB,FM,GA,AA,Cp,Dz,DB] t6abbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaa : t6abbaa.all (blocked 5 t5) = true := by
  simp only [t6abbaa, ReplayTree.all, n, ht6abbaaa, ht6abbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbabaa := (n (n (n (n (n z [BB,Gg,Gr,Ai,AO,BJ,CI] z) [BB,Gg,Gr,AA,AO,BJ,Cp] z) [BB,Gg,Gv,GA,Ai,CI,CZ] (n (n z [BB,Gg,Gv,GX,Ai,Cp,CZ] z) [BB,Gg,Gv,Ai,AL,BJ,CI] z)) [BB,Gg,Gv,Ai,BJ,CI,CZ] (n (n (n z [BB,Gg,Gv,Ai,Cp,CI,CZ] z) [BB,Gg,Gv,Ai,CI,CZ] z) [BB,Gg,Gv,AA,AL,BJ,Cp] (n (n z [BB,Gg,Gv,AA,AO,BJ,Cp] z) [BB,Gg,GA,GU,Ai,CI,CZ] z))) [BB,Gg,GA,GX,Ai,Cp,CZ] (n (n (n (n z [BB,Gg,GA,GZ,Ai,CI,CZ] z) [BB,Gg,GA,GZ,AA,Cp,CZ] z) [BB,Gg,GA,Ai,Ak,CI,CZ] (n (n z [BB,Gg,GA,Ai,Au,CI,CZ] z) [BB,Gg,GA,Ai,AA,Cp,CV] z)) [BB,Gg,GA,Ai,AA,CI,CZ] (n (n (n z [BB,Gg,GA,Ai,AL,BJ,CI] z) [BB,Gg,GA,Ai,AO,CI,CZ] z) [BB,Gg,GA,Ai,Be,CI,CZ] (n z [BB,Gg,GA,Ai,Bo,CI,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabaa : t6abbabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbabab := (n (n (n (n (n z [BB,Gg,GA,Ai,BF,CI,CV] z) [BB,Gg,GA,Ai,BF,CI,CZ] z) [BB,Gg,GA,Ai,BJ,CI,CV] (n (n z [BB,Gg,GA,Ai,BJ,CI,CZ] z) [BB,Gg,GA,Ai,BP,CI,CZ] z)) [BB,Gg,GA,Ai,Cd,CI,CZ] (n (n (n z [BB,Gg,GA,Ai,Cg,Cp,CV] z) [BB,Gg,GA,Ai,Cg,Cp,CZ] z) [BB,Gg,GA,Ai,Cl,CI,CZ] (n (n z [BB,Gg,GA,Ai,Cp,CI,CV] z) [BB,Gg,GA,Ai,Cp,CI,CZ] z))) [BB,Gg,GA,Ai,Cv,CI,CZ] (n (n (n (n z [BB,Gg,GA,Ai,CA,CI,CZ] z) [BB,Gg,GA,Ai,CI,CI,CZ] z) [BB,Gg,GA,Ai,CI,CJ,CZ] (n (n z [BB,Gg,GA,Ai,CI,CK,CZ] z) [BB,Gg,GA,Ai,CI,CV] z)) [BB,Gg,GA,Ai,CI,CZ] (n (n (n z [BB,Gg,GA,Ai,CI,CZ,CZ] z) [BB,Gg,GA,Ai,CI,CZ,Di] z) [BB,Gg,GA,Ai,CI,CZ,Dk] (n z [BB,Gg,GA,Ai,CI,CZ,Do] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabab : t6abbabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbaba := (n t6abbabaa [BB,Gg,GA,Ai,Bp,CI,CZ] t6abbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbaba : t6abbaba.all (blocked 5 t5) = true := by
  simp only [t6abbaba, ReplayTree.all, n, ht6abbabaa, ht6abbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbabba := (n (n (n (n (n z [BB,Gg,GA,Ai,CI,CZ,Dt] z) [BB,Gg,GA,Ai,CI,CZ,Dv] z) [BB,Gg,GA,Ai,CI,CZ,Dz] (n (n z [BB,Gg,GA,Ai,CI,CZ,DB] z) [BB,Gg,GA,Ai,CI,CZ,DD] z)) [BB,Gg,GA,Ai,CI,CZ,DM] (n (n (n z [BB,Gg,GA,Ai,CI,CZ,DU] z) [BB,Gg,GA,Ai,CI,CZ,El] z) [BB,Gg,GA,Ai,CI,CZ,Ey] (n (n z [BB,Gg,GA,Ai,CI,CZ,EF] z) [BB,Gg,GA,Ai,CI,CZ,EW] z))) [BB,Gg,GA,Ai,CI,CZ,Fe] (n (n (n (n z [BB,Gg,GA,Ai,CI,CZ,Fj] z) [BB,Gg,GA,Ai,CI,CZ,Fw] z) [BB,Gg,GA,AA,AL,BJ,Cp] (n (n z [BB,Gg,GA,AA,AO,BF,Cp] z) [BB,Gg,GA,AA,AO,BJ,Cp] z)) [BB,Gg,GA,AA,AO,BJ,CI] (n (n (n z [BB,Gg,GA,AA,AO,BJ,El] z) [BB,Gg,GA,AA,AO,Cd,Cp] z) [BB,Gg,GA,AA,AO,Cp,CZ] (n z [BB,Gg,GA,AA,AO,Cp,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabba : t6abbabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbabbb := (n (n (n (n (n z [BB,Gg,GA,AA,BF,Cp,CV] z) [BB,Gg,GA,AA,BJ,Cp,CV] z) [BB,Gg,GA,AA,BJ,CI,CZ] (n (n z [BB,Gg,GA,AA,Cp,CI,CZ] z) [BB,Gg,GA,AA,Cp,CV] z)) [BB,Gg,GA,AA,Cp,CZ,Do] (n (n (n z [BB,Gg,GA,AA,CI,CZ] z) [BB,Gg,GA,BJ,CI,CZ,EF] z) [BB,Gg,GA,Cp,CI,CZ,EF] (n z [BB,Gg,GA,CI,CZ,EF] z))) [BB,Gg,GF,AA,AO,BJ,Cp] (n (n (n (n z [BB,Gg,GU,Ai,BJ,CI,CZ] z) [BB,Gg,GU,Ai,Cp,CI,CZ] z) [BB,Gg,GU,Ai,CI,CZ] (n (n z [BB,Gg,GU,AA,AO,BJ,Cp] z) [BB,Gg,GX,Ai,AL,BJ,Cp] z)) [BB,Gg,GX,Ai,AO,BJ,Cp] (n (n (n z [BB,Gg,GZ,AA,AO,BJ,Cp] z) [BB,Gg,Ai,AA,AL,BJ,Cp] z) [BB,Gg,Ai,AA,AO,BF,Cp] (n z [BB,Gg,Ai,AA,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabbb : t6abbabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbabb := (n t6abbabba [BB,Gg,GA,AA,AO,Cp,EF] t6abbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbabb : t6abbabb.all (blocked 5 t5) = true := by
  simp only [t6abbabb, ReplayTree.all, n, ht6abbabba, ht6abbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbab := (n t6abbaba [BB,Gg,GA,Ai,CI,CZ,Dq] t6abbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbab : t6abbab.all (blocked 5 t5) = true := by
  simp only [t6abbab, ReplayTree.all, n, ht6abbaba, ht6abbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abba := (n t6abbaa [BB,Gg,Gr,GA,AA,Cp,CZ] t6abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abba : t6abba.all (blocked 5 t5) = true := by
  simp only [t6abba, ReplayTree.all, n, ht6abbaa, ht6abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbaaa := (n (n (n (n (n z [BB,Gg,Ai,AA,AO,BJ,El] z) [BB,Gg,Ai,AA,AO,Cd,Cp] z) [BB,Gg,Ai,AA,AO,Cp,CZ] (n (n z [BB,Gg,Ai,AA,AO,Cp,DB] z) [BB,Gg,Ai,AA,AO,Cp,EF] z)) [BB,Gg,Ai,AL,BJ,Cp,CI] (n (n (n z [BB,Gg,Ai,AL,BJ,CI] z) [BB,Gg,Ai,AO,Be,BJ,CI] z) [BB,Gg,Ai,AO,BF,Cg,Cp] (n (n z [BB,Gg,Ai,AO,BJ,Cg,Cp] z) [BB,Gg,Ai,AO,BJ,Cl,CI] z))) [BB,Gg,Ai,AO,BJ,CI,CZ] (n (n (n (n z [BB,Gg,Ai,AO,Cp,CI,CZ] z) [BB,Gg,Ai,AO,CI,CZ] z) [BB,Gg,Ai,Bo,BJ,CI,CZ] (n (n z [BB,Gg,Ai,Bo,Cp,CI,CZ] z) [BB,Gg,Ai,Bo,CI,CZ] z)) [BB,Gg,Ai,BJ,CI,CZ,El] (n (n (n z [BB,Gg,Ai,Cp,CI,CZ,El] z) [BB,Gg,Ai,CI,CZ,El] z) [BB,Gg,Ak,AA,AO,BJ,Cp] (n z [BB,Gg,Au,AA,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaaa : t6abbbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbaab := (n (n (n (n (n z [BB,Gg,AA,AB,AO,BJ,Cp] z) [BB,Gg,AA,AC,AO,BJ,Cp] z) [BB,Gg,AA,AL,BJ,Cp] (n (n z [BB,Gg,AA,AO,AO,BJ,Cp] z) [BB,Gg,AA,AO,AV,BJ,Cp] z)) [BB,Gg,AA,AO,AZ,BJ,Cp] (n (n (n z [BB,Gg,AA,AO,Be,BJ,Cp] z) [BB,Gg,AA,AO,Bg,BJ,Cp] z) [BB,Gg,AA,AO,Bk,BJ,Cp] (n (n z [BB,Gg,AA,AO,Bl,BJ,Cp] z) [BB,Gg,AA,AO,Bo,BJ,Cp] z))) [BB,Gg,AA,AO,Bp,BJ,Cp] (n (n (n (n z [BB,Gg,AA,AO,Bs,BJ,Cp] z) [BB,Gg,AA,AO,BA,BJ,Cp] z) [BB,Gg,AA,AO,BF,BJ,Cp] (n (n z [BB,Gg,AA,AO,BF,Cp] z) [BB,Gg,AA,AO,BJ,Cd,Cp] z)) [BB,Gg,AA,AO,BJ,Cl,Cp] (n (n (n z [BB,Gg,AA,AO,BJ,Cp] z) [BB,Gg,AA,AO,BJ,Cp,Cv] z) [BB,Gg,AA,AO,BJ,Cp,CA] (n z [BB,Gg,AA,AO,BJ,Cp,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaab : t6abbbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbaa := (n t6abbbaaa [BB,Gg,AA,AA,AO,BJ,Cp] t6abbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaa : t6abbbaa.all (blocked 5 t5) = true := by
  simp only [t6abbbaa, ReplayTree.all, n, ht6abbbaaa, ht6abbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbaba := (n (n (n (n (n z [BB,Gg,AA,AO,BJ,Cp,Do] z) [BB,Gg,AA,AO,BJ,Cp,Dz] z) [BB,Gg,AA,AO,BJ,Cp,DB] (n (n z [BB,Gg,AA,AO,BJ,Cp,DU] z) [BB,Gg,AA,AO,BJ,Cp,El] z)) [BB,Gg,AA,AO,BJ,Cp,EF] (n (n (n z [BB,Gg,AA,AO,BJ,Cp,ER] z) [BB,Gg,AA,AO,BJ,Cp,EW] z) [BB,Gg,AA,AO,BJ,Cp,Fe] (n (n z [BB,Gg,AA,AO,BJ,Cp,Fj] z) [BB,Gg,AA,AO,BJ,Cp,Fs] z))) [BB,Gg,AA,AO,BJ,CI] (n (n (n (n z [BB,Gg,AA,AO,BJ,El] z) [BB,Gg,AA,AO,Cd,Cp] z) [BB,Gg,AA,AO,Cp,CZ] (n (n z [BB,Gg,AA,AO,Cp,DB] z) [BB,Gg,AA,AO,Cp,EF] z)) [BM,CQ,FM,Gg,GA,Cp,EF] (n (n (n z [BM,CQ,FM,Gg,Ai,BJ,El] z) [BM,CQ,Gg,GA,Ai,Cp,CZ] z) [BM,CQ,Gg,Ai,AO,BJ,Cp] (n z [BM,FM,Gg,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbaba : t6abbbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbabb := (n (n (n (n (n z [BX,CQ,FM,Gg,Ai,BJ,El] z) [BX,CQ,Gg,GA,Ai,Cp,CZ] z) [BX,CQ,Gg,Ai,AO,BJ,Cp] (n (n z [BX,FM,Gg,GA,Ai,BJ,CI] z) [BX,FM,Gg,GA,AA,BJ,Cp] z)) [Cj,CQ,FM,Gg,GA,Cp,EF] (n (n (n z [Cj,CQ,FM,Gg,Ai,BJ,El] z) [Cj,CQ,Gg,GA,Ai,Cp,CZ] z) [Cj,CQ,Gg,Ai,AO,BJ,Cp] (n z [Cj,FM,Gg,GA,Ai,BJ,CI] z))) [Cu,CQ,FM,Gg,GA,Cp,EF] (n (n (n (n z [Cu,CQ,FM,Gg,Ai,BJ,El] z) [Cu,CQ,Gg,GA,Ai,Cp,CZ] z) [Cu,CQ,Gg,Ai,AO,BJ,Cp] (n (n z [Cu,FM,Gg,GA,Ai,BJ,CI] z) [Cu,FM,Gg,GA,AA,BJ,Cp] z)) [CF,CQ,FM,Gg,GA,Cp,EF] (n (n (n z [CF,CQ,FM,Gg,Ai,BJ,El] z) [CF,CQ,Gg,GA,Ai,Cp,CZ] z) [CF,CQ,Gg,Ai,AO,BJ,Cp] (n z [CF,FE,Gg,GA,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbabb : t6abbbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbab := (n t6abbbaba [BX,CQ,FM,Gg,GA,Cp,EF] t6abbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbab : t6abbbab.all (blocked 5 t5) = true := by
  simp only [t6abbbab, ReplayTree.all, n, ht6abbbaba, ht6abbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbba := (n t6abbbaa [BB,Gg,AA,AO,BJ,Cp,CZ] t6abbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbba : t6abbba.all (blocked 5 t5) = true := by
  simp only [t6abbba, ReplayTree.all, n, ht6abbbaa, ht6abbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbbaa := (n (n (n (n (n z [CF,FM,Gb,Gg,Ai,BJ,El] z) [CF,FM,Gg,Gv,Ai,BJ,Cp] z) [CF,FM,Gg,GA,Ai,BF,Cp] (n (n z [CF,FM,Gg,GA,Ai,BJ,Cp] z) [CF,FM,Gg,GA,Ai,BJ,CH] z)) [CF,FM,Gg,GA,Ai,BJ,CI] (n (n (n z [CF,FM,Gg,GA,Ai,BJ,El] z) [CF,FM,Gg,GA,Ai,Cd,Cp] z) [CF,FM,Gg,GA,Ai,Ck,Cp] (n (n z [CF,FM,Gg,GA,Ai,Cp,CZ] z) [CF,FM,Gg,GA,Ai,Cp,Dk] z))) [CF,FM,Gg,GA,Ai,Cp,DB] (n (n (n (n z [CF,FM,Gg,GA,Ai,Cp,EF] z) [CF,FM,Gg,GA,Az,BJ,Cp] z) [CF,FM,Gg,GA,AA,BJ,Cp] (n (n z [CF,FM,Gg,GA,BJ,Cp,EF] z) [CF,FM,Gg,GA,Cp,EF] z)) [CF,FM,Gg,GU,Ai,BJ,Cp] (n (n (n z [CF,FM,Gg,GY,Ai,BJ,Cp] z) [CF,FM,Gg,Ai,AO,BJ,Cp] z) [CF,FM,Gg,Ai,AZ,BJ,Cp] (n z [CF,FM,Gg,Ai,Bo,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbaa : t6abbbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbbab := (n (n (n (n (n z [CF,FM,Gg,Ai,BJ,El] z) [CF,FM,Gp,GA,Ai,BJ,Cp] z) [CF,FM,Gq,GA,Ai,BJ,Cp] (n (n z [CF,FW,Gg,GA,Ai,BJ,Cp] z) [CF,FX,Gg,GA,Ai,BJ,Cp] z)) [CF,Gb,Gg,GA,Ai,Cp,CZ] (n (n (n z [CF,Gb,Gg,Ai,AO,BJ,Cp] z) [CF,Gg,GA,Ai,AO,BJ,Cp] z) [CF,Gg,GA,Ai,Be,BJ,Cp] (n (n z [CF,Gg,GA,Ai,BJ,Cp,CZ] z) [CF,Gg,GA,Ai,BJ,Cp,Do] z))) [CF,Gg,GA,Ai,Cp,CZ] (n (n (n (n z [CF,Gg,GA,Ai,Cp,CZ,Dk] z) [CF,Gg,Ai,AO,AZ,BJ,Cp] z) [CF,Gg,Ai,AO,BJ,Cp] (n (n z [CQ,Dx,FM,Gg,GA,Cp,EF] z) [CQ,Dx,FM,Gg,Ai,BJ,El] z)) [CQ,Dx,Gg,GA,Ai,Cp,CZ] (n (n (n z [CQ,Dx,Gg,Ai,AO,BJ,Cp] z) [CQ,DI,Gg,GU,Ai,Cp,CZ] z) [CQ,DI,Gg,Ai,AO,Cd,Cp] (n z [CQ,DT,FM,Gg,GU,Ai,BF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbab : t6abbbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbba := (n t6abbbbaa [CF,FM,Gg,Ai,BJ,Cp,El] t6abbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbba : t6abbbba.all (blocked 5 t5) = true := by
  simp only [t6abbbba, ReplayTree.all, n, ht6abbbbaa, ht6abbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbbba := (n (n (n (n (n z [CQ,DT,FM,Gp,Ai,BJ,El] z) [CQ,DT,FM,GU,Ai,BJ,Dz] z) [CQ,DT,Gg,GU,Ai,Cp,CZ] (n (n z [CQ,DT,Gg,Ai,AO,Cd,Cp] z) [CQ,Eq,FM,Gg,GA,Cp,EF] z)) [CQ,Eq,FM,Gg,Ai,BJ,El] (n (n (n z [CQ,Eq,Gg,GA,Ai,Cp,CZ] z) [CQ,Eq,Gg,Ai,AO,BJ,Cp] z) [CQ,EM,FM,Gg,Gv,Cd,Cp] (n (n z [CQ,EM,FM,Gp,Gv,BJ,Cp] z) [CQ,EM,FM,Gp,GA,Cp,EF] z))) [CQ,EM,FM,GA,Bp,Cd,Cp] (n (n (n (n z [CQ,EM,Gg,GU,Ai,Cp,CZ] z) [CQ,EM,Gg,Ai,AO,Cd,Cp] z) [CQ,Fi,FM,Gg,GA,Cp,EF] (n (n z [CQ,Fi,FM,Gg,Ai,BJ,El] z) [CQ,Fi,Gg,GA,Ai,Cp,CZ] z)) [CQ,Fi,Gg,Ai,AO,BJ,Cp] (n (n (n z [CQ,FE,Gb,Gg,GA,Cp,EF] z) [CQ,FE,Gb,Gg,Ai,BJ,El] z) [CQ,FE,Gg,GA,Ai,Cp,Dk] (n z [CQ,FE,Gg,GU,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbba : t6abbbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbbbb := (n (n (n (n (n z [CQ,FE,Gg,Ai,AZ,BJ,Cp] z) [CQ,FE,Gk,GA,Ai,Cd,Cp] z) [CQ,FE,Gk,GU,Ai,BJ,Cp] (n (n z [CQ,FE,Gp,GA,Ai,Cp,CZ] z) [CQ,FE,Gp,Ai,AO,BJ,Cp] z)) [CQ,FE,Gu,GA,Ai,BJ,Cp] (n (n (n z [CQ,FL,Gg,GA,Ai,Cd,Cp] z) [CQ,FL,Gg,GU,Ai,BJ,Cp] z) [CQ,FL,Gp,GA,Ai,BJ,Cp] (n z [CQ,FM,FT,Gg,GA,Cp,EF] z))) [CQ,FM,FT,Gg,Ai,BJ,El] (n (n (n (n z [CQ,FM,FW,Gg,GA,Cp,EF] z) [CQ,FM,FW,Gg,Ai,BJ,El] z) [CQ,FM,Gb,Gg,Gv,Cp,EF] (n (n z [CQ,FM,Gb,Gg,GA,Ai,Co] z) [CQ,FM,Gb,Gg,GA,Cp,EA] z)) [CQ,FM,Gb,Gg,GA,Cp,EF] (n (n (n z [CQ,FM,Gb,Gg,GA,El,EF] z) [CQ,FM,Gb,Gg,Ag,BJ,Cp] z) [CQ,FM,Gb,Gg,Ai,BF,El] (n z [CQ,FM,Gb,Gg,Ai,BJ,Eh] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbbb : t6abbbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6abbbbb := (n t6abbbbba [CQ,FE,Gg,Ai,AO,Cd,Cp] t6abbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbbb : t6abbbbb.all (blocked 5 t5) = true := by
  simp only [t6abbbbb, ReplayTree.all, n, ht6abbbbba, ht6abbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbbb := (n t6abbbba [CQ,DT,FM,Gp,GA,Ai,BF] t6abbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbbb : t6abbbb.all (blocked 5 t5) = true := by
  simp only [t6abbbb, ReplayTree.all, n, ht6abbbba, ht6abbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abbb := (n t6abbba [CF,FM,Gb,Gg,GA,Cp,EF] t6abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abbb : t6abbb.all (blocked 5 t5) = true := by
  simp only [t6abbb, ReplayTree.all, n, ht6abbba, ht6abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6abb := (n t6abba [BB,Gg,Ai,AA,AO,BJ,CI] t6abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6abb : t6abb.all (blocked 5 t5) = true := by
  simp only [t6abb, ReplayTree.all, n, ht6abba, ht6abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ab := (n t6aba [BB,FM,Gp,Gv,Ai,BJ,CI] t6abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ab : t6ab.all (blocked 5 t5) = true := by
  simp only [t6ab, ReplayTree.all, n, ht6aba, ht6abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6a := (n t6aa [BB,CQ,Gg,AA,AO,Cp,CZ] t6ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6a : t6a.all (blocked 5 t5) = true := by
  simp only [t6a, ReplayTree.all, n, ht6aa, ht6ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaaaaa := (n (n (n (n (n z [CQ,FM,Gb,Gg,Ai,DB,El] z) [CQ,FM,Gb,Gg,Ai,El,EF] z) [CQ,FM,Gb,Gg,Bo,Cp,EF] (n (n z [CQ,FM,Gb,Gg,BJ,El,EF] z) [CQ,FM,Gb,Gg,Cp,El,EF] z)) [CQ,FM,Gb,Gg,El,EF] (n (n (n z [CQ,FM,Gb,GA,Ai,Cp,Dy] z) [CQ,FM,Gb,Ai,Bm,BJ,Cp] z) [CQ,FM,Gb,Ai,Bo,Cp,DB] (n (n z [CQ,FM,Gg,Gm,GA,Cp,EF] z) [CQ,FM,Gg,Gm,Ai,BJ,El] z))) [CQ,FM,Gg,Gp,Gv,Cp,EF] (n (n (n (n z [CQ,FM,Gg,Gp,GA,Ai,Co] z) [CQ,FM,Gg,Gp,GA,Cp,EA] z) [CQ,FM,Gg,Gp,GA,Cp,EF] (n (n z [CQ,FM,Gg,Gp,GA,El,EF] z) [CQ,FM,Gg,Gp,Ag,BJ,Cp] z)) [CQ,FM,Gg,Gp,Ai,BF,El] (n (n (n z [CQ,FM,Gg,Gp,Ai,BJ,Eh] z) [CQ,FM,Gg,Gp,Ai,BJ,El] z) [CQ,FM,Gg,Gp,Ai,DB,El] (n z [CQ,FM,Gg,Gp,Ai,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaaa : t6baaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaaab := (n (n (n (n (n z [CQ,FM,Gg,Gp,BJ,El,EF] z) [CQ,FM,Gg,Gp,Cp,El,EF] z) [CQ,FM,Gg,Gp,El,EF] (n (n z [CQ,FM,Gg,Gu,GA,Cp,EF] z) [CQ,FM,Gg,Gu,Ai,BJ,El] z)) [CQ,FM,Gg,Gv,GP,Cp,EF] (n (n (n z [CQ,FM,Gg,Gv,GU,Cp,EF] z) [CQ,FM,Gg,Gv,Ai,BW,Cp] z) [CQ,FM,Gg,Gv,Ai,Ca,Cp] (n (n z [CQ,FM,Gg,Gv,Ai,Cd,Cp] z) [CQ,FM,Gg,Gv,Ai,Cd,CI] z))) [CQ,FM,Gg,Gv,Ai,Cd,Eh] (n (n (n (n z [CQ,FM,Gg,Gv,Ai,Cp,Dk] z) [CQ,FM,Gg,Gv,Ai,Cp,DK] z) [CQ,FM,Gg,Gv,Ai,Cp,Ec] (n (n z [CQ,FM,Gg,Gv,Ak,Cd,Cp] z) [CQ,FM,Gg,Gv,AA,Cd,Cp] z)) [CQ,FM,Gg,Gv,Be,Cd,Cp] (n (n (n z [CQ,FM,Gg,Gv,Cd,Cp,EF] z) [CQ,FM,Gg,Gv,Cd,Cp,EW] z) [CQ,FM,Gg,Gx,Ai,Cd,Cp] (n z [CQ,FM,Gg,Gy,Ai,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaab : t6baaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaaa := (n t6baaaaaa [CQ,FM,Gg,Gp,Bo,Cp,EF] t6baaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaa : t6baaaaa.all (blocked 5 t5) = true := by
  simp only [t6baaaaa, ReplayTree.all, n, ht6baaaaaa, ht6baaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaaaba := (n (n (n (n (n z [CQ,FM,Gg,GA,GM,Cp,EF] z) [CQ,FM,Gg,GA,GP,Cp,EF] z) [CQ,FM,Gg,GA,GU,Ai,Co] (n (n z [CQ,FM,Gg,GA,GU,Cp,EA] z) [CQ,FM,Gg,GA,GU,Cp,EF] z)) [CQ,FM,Gg,GA,GU,El,EF] (n (n (n z [CQ,FM,Gg,GA,Ag,Cd,Cp] z) [CQ,FM,Gg,GA,Ai,BR,Cp] z) [CQ,FM,Gg,GA,Ai,BR,CI] (n (n z [CQ,FM,Gg,GA,Ai,BW,Cp] z) [CQ,FM,Gg,GA,Ai,BW,CI] z))) [CQ,FM,Gg,GA,Ai,BW,Do] (n (n (n (n z [CQ,FM,Gg,GA,Ai,BW,EW] z) [CQ,FM,Gg,GA,Ai,BY,Cp] z) [CQ,FM,Gg,GA,Ai,BZ,Cp] (n (n z [CQ,FM,Gg,GA,Ai,Ca,Cp] z) [CQ,FM,Gg,GA,Ai,Ca,Cy] z)) [CQ,FM,Gg,GA,Ai,Ca,CI] (n (n (n z [CQ,FM,Gg,GA,Ai,Ca,El] z) [CQ,FM,Gg,GA,Ai,Cb,Cp] z) [CQ,FM,Gg,GA,Ai,Cc,Cp] (n z [CQ,FM,Gg,GA,Ai,Cd,Co] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaaba : t6baaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaabb := (n (n (n (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cq] z) [CQ,FM,Gg,GA,Ai,Cd,Cr] z) [CQ,FM,Gg,GA,Ai,Cd,Cw] (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cy] z) [CQ,FM,Gg,GA,Ai,Cd,CI] z)) [CQ,FM,Gg,GA,Ai,Cd,CP] (n (n (n z [CQ,FM,Gg,GA,Ai,Cd,Dl] z) [CQ,FM,Gg,GA,Ai,Cd,Eh] z) [CQ,FM,Gg,GA,Ai,Ce,Cp] (n (n z [CQ,FM,Gg,GA,Ai,Ck,Cp] z) [CQ,FM,Gg,GA,Ai,Cm,Cp] z))) [CQ,FM,Gg,GA,Ai,Co,Cz] (n (n (n (n z [CQ,FM,Gg,GA,Ai,Co,DK] z) [CQ,FM,Gg,GA,Ai,Cp,Cz] z) [CQ,FM,Gg,GA,Ai,Cp,CC] (n (n z [CQ,FM,Gg,GA,Ai,Cp,CO] z) [CQ,FM,Gg,GA,Ai,Cp,Dc] z)) [CQ,FM,Gg,GA,Ai,Cp,Dg] (n (n (n z [CQ,FM,Gg,GA,Ai,Cp,Dh] z) [CQ,FM,Gg,GA,Ai,Cp,Dk] z) [CQ,FM,Gg,GA,Ai,Cp,DG] (n z [CQ,FM,Gg,GA,Ai,Cp,DJ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaabb : t6baaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaab := (n t6baaaaba [CQ,FM,Gg,GA,Ai,Cd,Cp] t6baaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaab : t6baaaab.all (blocked 5 t5) = true := by
  simp only [t6baaaab, ReplayTree.all, n, ht6baaaaba, ht6baaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaaa := (n t6baaaaa [CQ,FM,Gg,Gz,Ai,Cd,Cp] t6baaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaa : t6baaaa.all (blocked 5 t5) = true := by
  simp only [t6baaaa, ReplayTree.all, n, ht6baaaaa, ht6baaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaabaa := (n (n (n (n (n z [CQ,FM,Gg,GA,Ai,Cp,DP] z) [CQ,FM,Gg,GA,Ai,Cp,Ec] z) [CQ,FM,Gg,GA,Ai,CI,Dk] (n (n z [CQ,FM,Gg,GA,Ai,CI,DK] z) [CQ,FM,Gg,GA,Aj,Cd,Cp] z)) [CQ,FM,Gg,GA,Al,Cd,Cp] (n (n (n z [CQ,FM,Gg,GA,Am,Cd,Cp] z) [CQ,FM,Gg,GA,Ao,Cd,Cp] z) [CQ,FM,Gg,GA,Ar,BJ,Cy] (n (n z [CQ,FM,Gg,GA,Ar,Ca,Cp] z) [CQ,FM,Gg,GA,Ar,Cd,Cp] z))) [CQ,FM,Gg,GA,AA,BW,Cp] (n (n (n (n z [CQ,FM,Gg,GA,AA,Ca,Cp] z) [CQ,FM,Gg,GA,AA,Cd,Cp] z) [CQ,FM,Gg,GA,AA,Cd,CI] (n (n z [CQ,FM,Gg,GA,AA,Cp,Dk] z) [CQ,FM,Gg,GA,AA,Cp,DK] z)) [CQ,FM,Gg,GA,AE,Cd,Cp] (n (n (n z [CQ,FM,Gg,GA,AZ,Cp,EF] z) [CQ,FM,Gg,GA,Bb,Cd,Cp] z) [CQ,FM,Gg,GA,Bx,Cp,EF] (n z [CQ,FM,Gg,GA,BW,Cp,EA] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabaa : t6baaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaabab := (n (n (n (n (n z [CQ,FM,Gg,GA,Ca,Cp,EF] z) [CQ,FM,Gg,GA,Ca,Cp,EL] z) [CQ,FM,Gg,GA,Cd,Cp,EA] (n (n z [CQ,FM,Gg,GA,Cd,Cp,EF] z) [CQ,FM,Gg,GA,Cd,Cp,ER] z)) [CQ,FM,Gg,GA,Cd,CI,EF] (n (n (n z [CQ,FM,Gg,GA,Cd,El,EF] z) [CQ,FM,Gg,GA,Cp,Dk,EF] z) [CQ,FM,Gg,GA,Cp,DK,EF] (n (n z [CQ,FM,Gg,GA,Cp,Ed,EF] z) [CQ,FM,Gg,GB,Ai,Cd,Cp] z))) [CQ,FM,Gg,GC,Ai,Cd,Cp] (n (n (n (n z [CQ,FM,Gg,GD,Ai,Cd,Cp] z) [CQ,FM,Gg,GE,Ai,Cd,Cp] z) [CQ,FM,Gg,GG,Ai,Cd,Cp] (n (n z [CQ,FM,Gg,GI,Ai,BJ,Cp] z) [CQ,FM,Gg,GI,AA,BJ,Cp] z)) [CQ,FM,Gg,GM,Ai,BF,Cp] (n (n (n z [CQ,FM,Gg,GM,Ai,BJ,Cp] z) [CQ,FM,Gg,GM,Ai,BJ,Cy] z) [CQ,FM,Gg,GM,Ai,BJ,CI] (n z [CQ,FM,Gg,GM,Ai,BJ,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabab : t6baaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaaba := (n t6baaabaa [CQ,FM,Gg,GA,BW,Cp,EF] t6baaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaaba : t6baaaba.all (blocked 5 t5) = true := by
  simp only [t6baaaba, ReplayTree.all, n, ht6baaabaa, ht6baaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaabba := (n (n (n (n (n z [CQ,FM,Gg,GM,Ai,Ca,Cp] z) [CQ,FM,Gg,GM,Ai,Cd,Cp] z) [CQ,FM,Gg,GM,Ai,Cp,CZ] (n (n z [CQ,FM,Gg,GM,Ai,Cp,DB] z) [CQ,FM,Gg,GM,Ai,Cp,EF] z)) [CQ,FM,Gg,GM,Ar,BJ,Cp] (n (n (n z [CQ,FM,Gg,GM,AA,BJ,Cp] z) [CQ,FM,Gg,GM,BJ,Cp,EF] z) [CQ,FM,Gg,GM,Cp,EF] (n (n z [CQ,FM,Gg,GN,Ai,BJ,Cp] z) [CQ,FM,Gg,GP,Ai,BF,Cp] z))) [CQ,FM,Gg,GP,Ai,BJ,Cp] (n (n (n (n z [CQ,FM,Gg,GP,Ai,BJ,CI] z) [CQ,FM,Gg,GP,Ai,BJ,Eh] z) [CQ,FM,Gg,GP,Ai,BJ,El] (n (n z [CQ,FM,Gg,GP,Ai,Cd,Cp] z) [CQ,FM,Gg,GP,Ai,Cp,CZ] z)) [CQ,FM,Gg,GP,Ai,Cp,DB] (n (n (n z [CQ,FM,Gg,GP,Ai,Cp,DS] z) [CQ,FM,Gg,GP,Ai,Cp,Ec] z) [CQ,FM,Gg,GP,Ai,Cp,EF] (n z [CQ,FM,Gg,GP,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabba : t6baaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaabbb := (n (n (n (n (n z [CQ,FM,Gg,GP,BJ,Cp,EW] z) [CQ,FM,Gg,GQ,Ai,BJ,Cp] z) [CQ,FM,Gg,GR,Ai,BJ,Cp] (n (n z [CQ,FM,Gg,GT,Ai,BJ,Cp] z) [CQ,FM,Gg,GU,GZ,Cp,EF] z)) [CQ,FM,Gg,GU,Ag,BJ,Cp] (n (n (n z [CQ,FM,Gg,GU,Ai,BF,Cp] z) [CQ,FM,Gg,GU,Ai,BF,Cv] z) [CQ,FM,Gg,GU,Ai,BF,CI] (n z [CQ,FM,Gg,GU,Ai,BF,Do] z))) [CQ,FM,Gg,GU,Ai,BF,El] (n (n (n (n z [CQ,FM,Gg,GU,Ai,BF,EW] z) [CQ,FM,Gg,GU,Ai,BG,Cp] z) [CQ,FM,Gg,GU,Ai,BH,Cp] (n (n z [CQ,FM,Gg,GU,Ai,BI,Cp] z) [CQ,FM,Gg,GU,Ai,BJ,Co] z)) [CQ,FM,Gg,GU,Ai,BJ,Cp] (n (n (n z [CQ,FM,Gg,GU,Ai,BJ,Cq] z) [CQ,FM,Gg,GU,Ai,BJ,Cr] z) [CQ,FM,Gg,GU,Ai,BJ,Cs] (n z [CQ,FM,Gg,GU,Ai,BJ,Cw] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabbb : t6baaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baaabb := (n t6baaabba [CQ,FM,Gg,GP,Be,BJ,Cp] t6baaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaabb : t6baaabb.all (blocked 5 t5) = true := by
  simp only [t6baaabb, ReplayTree.all, n, ht6baaabba, ht6baaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaab := (n t6baaaba [CQ,FM,Gg,GM,Ai,BJ,Et] t6baaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaab : t6baaab.all (blocked 5 t5) = true := by
  simp only [t6baaab, ReplayTree.all, n, ht6baaaba, ht6baaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaa := (n t6baaaa [CQ,FM,Gg,GA,Ai,Cp,DK] t6baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaa : t6baaa.all (blocked 5 t5) = true := by
  simp only [t6baaa, ReplayTree.all, n, ht6baaaa, ht6baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabaaa := (n (n (n (n (n z [CQ,FM,Gg,GU,Ai,BJ,CI] z) [CQ,FM,Gg,GU,Ai,BJ,CP] z) [CQ,FM,Gg,GU,Ai,BJ,Dl] (n (n z [CQ,FM,Gg,GU,Ai,BJ,Eh] z) [CQ,FM,Gg,GU,Ai,BJ,El] z)) [CQ,FM,Gg,GU,Ai,BJ,Ey] (n (n (n z [CQ,FM,Gg,GU,Ai,BK,Cp] z) [CQ,FM,Gg,GU,Ai,BL,Cp] z) [CQ,FM,Gg,GU,Ai,BN,Cp] (n (n z [CQ,FM,Gg,GU,Ai,BO,Cp] z) [CQ,FM,Gg,GU,Ai,BQ,Cp] z))) [CQ,FM,Gg,GU,Ai,BW,Cp] (n (n (n (n z [CQ,FM,Gg,GU,Ai,Ca,Cp] z) [CQ,FM,Gg,GU,Ai,Cd,Cp] z) [CQ,FM,Gg,GU,Ai,Cd,CI] (n (n z [CQ,FM,Gg,GU,Ai,Co] z) [CQ,FM,Gg,GU,Ai,Co,Cp] z)) [CQ,FM,Gg,GU,Ai,Co,DB] (n (n (n z [CQ,FM,Gg,GU,Ai,Cp,Ct] z) [CQ,FM,Gg,GU,Ai,Cp,CM] z) [CQ,FM,Gg,GU,Ai,Cp,CT] (n z [CQ,FM,Gg,GU,Ai,Cp,CV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabaaa : t6baabaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabaab := (n (n (n (n (n z [CQ,FM,Gg,GU,Ai,Cp,Dk] z) [CQ,FM,Gg,GU,Ai,Cp,Dy] z) [CQ,FM,Gg,GU,Ai,Cp,DB] (n (n z [CQ,FM,Gg,GU,Ai,Cp,DD] z) [CQ,FM,Gg,GU,Ai,Cp,DK] z)) [CQ,FM,Gg,GU,Ai,Cp,DS] (n (n (n z [CQ,FM,Gg,GU,Ai,Cp,EA] z) [CQ,FM,Gg,GU,Ai,Cp,EF] z) [CQ,FM,Gg,GU,Ai,Cp,EO] (n (n z [CQ,FM,Gg,GU,Ai,Cp,Fw] z) [CQ,FM,Gg,GU,Ai,Cp,FB] z))) [CQ,FM,Gg,GU,Ai,CI,CZ] (n (n (n (n z [CQ,FM,Gg,GU,Ai,CI,DB] z) [CQ,FM,Gg,GU,Ai,DB,El] z) [CQ,FM,Gg,GU,Ai,El,EF] (n (n z [CQ,FM,Gg,GU,Aj,BJ,Cp] z) [CQ,FM,Gg,GU,Ak,Cp,EF] z)) [CQ,FM,Gg,GU,Al,BJ,Cp] (n (n (n z [CQ,FM,Gg,GU,Ao,BJ,Cp] z) [CQ,FM,Gg,GU,Ar,BJ,Cp] z) [CQ,FM,Gg,GU,AA,BF,Cp] (n z [CQ,FM,Gg,GU,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabaab : t6baabaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabaa := (n t6baabaaa [CQ,FM,Gg,GU,Ai,Cp,CZ] t6baabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabaa : t6baabaa.all (blocked 5 t5) = true := by
  simp only [t6baabaa, ReplayTree.all, n, ht6baabaaa, ht6baabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baababa := (n (n (n (n (n z [CQ,FM,Gg,GU,AA,BJ,El] z) [CQ,FM,Gg,GU,AA,Cd,Cp] z) [CQ,FM,Gg,GU,AA,Cp,CZ] (n (n z [CQ,FM,Gg,GU,AA,Cp,DB] z) [CQ,FM,Gg,GU,AA,Cp,EF] z)) [CQ,FM,Gg,GU,AE,BJ,Cp] (n (n (n z [CQ,FM,Gg,GU,AO,Cp,EF] z) [CQ,FM,Gg,GU,Bb,BJ,Cp] z) [CQ,FM,Gg,GU,Be,Cp,EF] (n (n z [CQ,FM,Gg,GU,Bo,Cp,EF] z) [CQ,FM,Gg,GU,Bp,Cp,EF] z))) [CQ,FM,Gg,GU,BF,Cp,EA] (n (n (n (n z [CQ,FM,Gg,GU,BJ,Cp,EA] z) [CQ,FM,Gg,GU,BJ,El,EF] z) [CQ,FM,Gg,GU,Cp,El,EF] (n (n z [CQ,FM,Gg,GU,Cp,EA] z) [CQ,FM,Gg,GU,Cp,EF,EW] z)) [CQ,FM,Gg,GU,El,EF] (n (n (n z [CQ,FM,Gg,GV,Ai,BJ,Cp] z) [CQ,FM,Gg,GY,Ai,BJ,Cp] z) [CQ,FM,Gg,Hb,Ai,BJ,Cp] (n z [CQ,FM,Gg,Ad,Ai,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baababa : t6baababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baababb := (n (n (n (n (n z [CQ,FM,Gg,Ag,Ai,Cd,Cp] z) [CQ,FM,Gg,Ag,As,BJ,Cp] z) [CQ,FM,Gg,Ag,Bo,Cd,Cp] (n (n z [CQ,FM,Gg,Ag,Bx,BJ,Cp] z) [CQ,FM,Gg,Ag,BJ,Cd,Cp] z)) [CQ,FM,Gg,Ag,Cd,Cp] (n (n (n z [CQ,FM,Gg,Ah,Ai,Cd,Cp] z) [CQ,FM,Gg,Ai,As,BJ,Cp] z) [CQ,FM,Gg,Ai,At,BJ,Cp] (n (n z [CQ,FM,Gg,Ai,AH,Cd,Cp] z) [CQ,FM,Gg,Ai,AL,Cd,Cp] z))) [CQ,FM,Gg,Ai,AO,BW,Cp] (n (n (n (n z [CQ,FM,Gg,Ai,AO,Ca,Cp] z) [CQ,FM,Gg,Ai,AO,Cd,Cp] z) [CQ,FM,Gg,Ai,AO,Cd,CI] (n (n z [CQ,FM,Gg,Ai,AO,Cp,Dk] z) [CQ,FM,Gg,Ai,AO,Cp,DK] z)) [CQ,FM,Gg,Ai,AQ,BJ,Cp] (n (n (n z [CQ,FM,Gg,Ai,AT,BJ,Cp] z) [CQ,FM,Gg,Ai,AX,BJ,Cp] z) [CQ,FM,Gg,Ai,AZ,BF,Cp] (n z [CQ,FM,Gg,Ai,AZ,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baababb : t6baababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabab := (n t6baababa [CQ,FM,Gg,Af,Ai,BJ,Cp] t6baababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabab : t6baabab.all (blocked 5 t5) = true := by
  simp only [t6baabab, ReplayTree.all, n, ht6baababa, ht6baababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baaba := (n t6baabaa [CQ,FM,Gg,GU,AA,BJ,CI] t6baabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baaba : t6baaba.all (blocked 5 t5) = true := by
  simp only [t6baaba, ReplayTree.all, n, ht6baabaa, ht6baabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabbaa := (n (n (n (n (n z [CQ,FM,Gg,Ai,AZ,BJ,El] z) [CQ,FM,Gg,Ai,AZ,Cd,Cp] z) [CQ,FM,Gg,Ai,AZ,Cp,CZ] (n (n z [CQ,FM,Gg,Ai,AZ,Cp,Dk] z) [CQ,FM,Gg,Ai,AZ,Cp,DB] z)) [CQ,FM,Gg,Ai,AZ,Cp,EF] (n (n (n z [CQ,FM,Gg,Ai,Bm,Cd,Cp] z) [CQ,FM,Gg,Ai,Bo,BW,Cp] z) [CQ,FM,Gg,Ai,Bo,Ca,Cp] (n (n z [CQ,FM,Gg,Ai,Bo,Cd,Cp] z) [CQ,FM,Gg,Ai,Bo,Cd,CI] z))) [CQ,FM,Gg,Ai,Bo,Cp,Dk] (n (n (n (n z [CQ,FM,Gg,Ai,Bo,Cp,DK] z) [CQ,FM,Gg,Ai,Bs,Cd,Cp] z) [CQ,FM,Gg,Ai,Bu,BJ,Cp] (n (n z [CQ,FM,Gg,Ai,Bw,BJ,Cp] z) [CQ,FM,Gg,Ai,Bx,BF,Cp] z)) [CQ,FM,Gg,Ai,Bx,BJ,Cp] (n (n (n z [CQ,FM,Gg,Ai,Bx,BJ,CI] z) [CQ,FM,Gg,Ai,Bx,BJ,El] z) [CQ,FM,Gg,Ai,Bx,Cd,Cp] (n z [CQ,FM,Gg,Ai,Bx,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbaa : t6baabbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabbab := (n (n (n (n (n z [CQ,FM,Gg,Ai,Bx,Cp,DK] z) [CQ,FM,Gg,Ai,Bx,Cp,EF] z) [CQ,FM,Gg,Ai,BE,BJ,Cp] (n (n z [CQ,FM,Gg,Ai,BF,BW,El] z) [CQ,FM,Gg,Ai,BF,Cd,El] z)) [CQ,FM,Gg,Ai,BF,Cp,Ea] (n (n (n z [CQ,FM,Gg,Ai,BJ,BW,El] z) [CQ,FM,Gg,Ai,BJ,Ca,El] z) [CQ,FM,Gg,Ai,BJ,Cd,Eh] (n (n z [CQ,FM,Gg,Ai,BJ,Cd,El] z) [CQ,FM,Gg,Ai,BJ,Cp,Ea] z))) [CQ,FM,Gg,Ai,BJ,Dk,El] (n (n (n (n z [CQ,FM,Gg,Ai,BJ,DK,El] z) [CQ,FM,Gg,Ai,BJ,Ed,El] z) [CQ,FM,Gg,Ai,BW,Cp,DR] (n (n z [CQ,FM,Gg,Ai,BW,Cp,Ea] z) [CQ,FM,Gg,Ai,BW,Cp,El] z)) [CQ,FM,Gg,Ai,Ca,Cp,El] (n (n (n z [CQ,FM,Gg,Ai,Ca,El] z) [CQ,FM,Gg,Ai,Cd,Cl,El] z) [CQ,FM,Gg,Ai,Cd,Cp,DR] (n z [CQ,FM,Gg,Ai,Cd,Cp,Eh] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbab : t6baabbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabba := (n t6baabbaa [CQ,FM,Gg,Ai,Bx,Cp,DB] t6baabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabba : t6baabba.all (blocked 5 t5) = true := by
  simp only [t6baabba, ReplayTree.all, n, ht6baabbaa, ht6baabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabbba := (n (n (n (n (n z [CQ,FM,Gg,Ai,Cd,Cp,Ev] z) [CQ,FM,Gg,Ai,Cd,Cp,Fs] z) [CQ,FM,Gg,Ai,Cd,Cp,Fz] (n (n z [CQ,FM,Gg,Ai,Cd,Cv,El] z) [CQ,FM,Gg,Ai,Cd,CI,El] z)) [CQ,FM,Gg,Ai,Cd,CZ,El] (n (n (n z [CQ,FM,Gg,Ai,Cd,Do,El] z) [CQ,FM,Gg,Ai,Cd,Dz,El] z) [CQ,FM,Gg,Ai,Cd,DB,El] (n (n z [CQ,FM,Gg,Ai,Cd,Eh] z) [CQ,FM,Gg,Ai,Cd,El,EF] z))) [CQ,FM,Gg,Ai,Cd,El,EW] (n (n (n (n z [CQ,FM,Gg,Ai,Cp,Dk,El] z) [CQ,FM,Gg,Ai,Cp,DK,El] z) [CQ,FM,Gg,Ai,DB,DK,El] (n (n z [CQ,FM,Gg,AA,AO,Cd,Cp] z) [CQ,FM,Gg,AA,AZ,BJ,Cp] z)) [CQ,FM,Gg,AA,Bo,Cd,Cp] (n (n (n z [CQ,FM,Gg,AA,Bx,BJ,Cp] z) [CQ,FM,Gg,Bo,Bx,Cp,EF] z) [CQ,FM,Gg,Bo,Cd,Cp,EF] (n z [CQ,FM,Gg,BJ,Cd,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbba : t6baabbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabbbb := (n (n (n (n (n z [CQ,FM,Gg,Cd,El,EF] z) [CQ,FM,Gh,GA,Ai,Cd,Cp] z) [CQ,FM,Gh,GU,Ai,BJ,Cp] (n (n z [CQ,FM,Gi,GA,Ai,Cd,Cp] z) [CQ,FM,Gi,GU,Ai,BJ,Cp] z)) [CQ,FM,Gj,GA,Ai,Cd,Cp] (n (n (n z [CQ,FM,Gj,GU,Ai,BJ,Cp] z) [CQ,FM,Gk,Gp,GA,Cp,EF] z) [CQ,FM,Gk,Gp,Ai,BJ,El] (n z [CQ,FM,Gm,Gv,Ai,BJ,Cp] z))) [CQ,FM,Gm,GA,Ai,BF,Cp] (n (n (n (n z [CQ,FM,Gm,GA,Ai,BJ,Cp] z) [CQ,FM,Gm,GA,Ai,BJ,Cy] z) [CQ,FM,Gm,GA,Ai,BJ,CI] (n (n z [CQ,FM,Gm,GA,Ai,BJ,El] z) [CQ,FM,Gm,GA,Ai,Ca,Cp] z)) [CQ,FM,Gm,GA,Ai,Cd,Cp] (n (n (n z [CQ,FM,Gm,GA,Ai,Cp,CZ] z) [CQ,FM,Gm,GA,Ai,Cp,DB] z) [CQ,FM,Gm,GA,Ai,Cp,DJ] (n z [CQ,FM,Gm,GA,Ai,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbbb : t6baabbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6baabbb := (n t6baabbba [CQ,FM,Gg,Cd,Cp,El,EF] t6baabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabbb : t6baabbb.all (blocked 5 t5) = true := by
  simp only [t6baabbb, ReplayTree.all, n, ht6baabbba, ht6baabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baabb := (n t6baabba [CQ,FM,Gg,Ai,Cd,Cp,El] t6baabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baabb : t6baabb.all (blocked 5 t5) = true := by
  simp only [t6baabb, ReplayTree.all, n, ht6baabba, ht6baabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baab := (n t6baaba [CQ,FM,Gg,Ai,AZ,BJ,CI] t6baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baab : t6baab.all (blocked 5 t5) = true := by
  simp only [t6baab, ReplayTree.all, n, ht6baaba, ht6baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baa := (n t6baaa [CQ,FM,Gg,GU,Ai,BJ,Cy] t6baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baa : t6baa.all (blocked 5 t5) = true := by
  simp only [t6baa, ReplayTree.all, n, ht6baaa, ht6baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babaaaa := (n (n (n (n (n z [CQ,FM,Gm,GA,AA,BJ,Cp] z) [CQ,FM,Gm,GA,BJ,Cp,EF] z) [CQ,FM,Gm,GA,Cp,EF] (n (n z [CQ,FM,Gm,GM,Ai,BJ,Cp] z) [CQ,FM,Gm,GU,Ai,BJ,Cp] z)) [CQ,FM,Gm,Ai,AO,BJ,Cp] (n (n (n z [CQ,FM,Gm,Ai,Bo,BJ,Cp] z) [CQ,FM,Gm,Ai,Bu,BJ,Cp] z) [CQ,FM,Gm,Ai,BJ,Cp,El] (n (n z [CQ,FM,Gm,Ai,BJ,El] z) [CQ,FM,Gn,GA,Ai,BJ,Cp] z))) [CQ,FM,Go,GA,Ai,BJ,Cp] (n (n (n (n z [CQ,FM,Gp,Gr,GA,Cp,EF] z) [CQ,FM,Gp,Gr,Ai,BJ,El] z) [CQ,FM,Gp,Gv,Ai,BF,Cp] (n (n z [CQ,FM,Gp,Gv,Ai,BJ,Cp] z) [CQ,FM,Gp,Gv,Ai,BJ,CI] z)) [CQ,FM,Gp,Gv,Ai,BJ,Eh] (n (n (n z [CQ,FM,Gp,Gv,Ai,Cd,Cp] z) [CQ,FM,Gp,Gv,Ai,Cp,CZ] z) [CQ,FM,Gp,Gv,Ai,Cp,DB] (n z [CQ,FM,Gp,Gv,Ai,Cp,DK] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaaa : t6babaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaaab := (n (n (n (n (n z [CQ,FM,Gp,Gv,Ai,Cp,EF] z) [CQ,FM,Gp,Gv,AA,BJ,Cp] z) [CQ,FM,Gp,Gv,Be,BJ,Cp] (n (n z [CQ,FM,Gp,Gv,BJ,Cp,EW] z) [CQ,FM,Gp,Gx,Ai,BJ,Cp] z)) [CQ,FM,Gp,Gy,Ai,BJ,Cp] (n (n (n z [CQ,FM,Gp,Gz,Ai,BJ,Cp] z) [CQ,FM,Gp,GA,Ag,BJ,Cp] z) [CQ,FM,Gp,GA,Ai,BF,Cp] (n (n z [CQ,FM,Gp,GA,Ai,BF,CI] z) [CQ,FM,Gp,GA,Ai,BF,Do] z))) [CQ,FM,Gp,GA,Ai,BF,EW] (n (n (n (n z [CQ,FM,Gp,GA,Ai,BG,Cp] z) [CQ,FM,Gp,GA,Ai,BH,Cp] z) [CQ,FM,Gp,GA,Ai,BI,Cp] (n (n z [CQ,FM,Gp,GA,Ai,BJ,Co] z) [CQ,FM,Gp,GA,Ai,BJ,Cp] z)) [CQ,FM,Gp,GA,Ai,BJ,Cq] (n (n (n z [CQ,FM,Gp,GA,Ai,BJ,Cr] z) [CQ,FM,Gp,GA,Ai,BJ,Cw] z) [CQ,FM,Gp,GA,Ai,BJ,Cy] (n z [CQ,FM,Gp,GA,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaab : t6babaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaaa := (n t6babaaaa [CQ,FM,Gp,Gv,Ai,Cp,DS] t6babaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaa : t6babaaa.all (blocked 5 t5) = true := by
  simp only [t6babaaa, ReplayTree.all, n, ht6babaaaa, ht6babaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babaaba := (n (n (n (n (n z [CQ,FM,Gp,GA,Ai,BJ,Dl] z) [CQ,FM,Gp,GA,Ai,BJ,Eh] z) [CQ,FM,Gp,GA,Ai,BK,Cp] (n (n z [CQ,FM,Gp,GA,Ai,BL,Cp] z) [CQ,FM,Gp,GA,Ai,BN,Cp] z)) [CQ,FM,Gp,GA,Ai,BO,Cp] (n (n (n z [CQ,FM,Gp,GA,Ai,BQ,Cp] z) [CQ,FM,Gp,GA,Ai,BW,Cp] z) [CQ,FM,Gp,GA,Ai,Ca,Cp] (n (n z [CQ,FM,Gp,GA,Ai,Cd,Cp] z) [CQ,FM,Gp,GA,Ai,Cd,CI] z))) [CQ,FM,Gp,GA,Ai,Co] (n (n (n (n z [CQ,FM,Gp,GA,Ai,Co,Cp] z) [CQ,FM,Gp,GA,Ai,Co,DB] z) [CQ,FM,Gp,GA,Ai,Co,DK] (n (n z [CQ,FM,Gp,GA,Ai,Cp,Ct] z) [CQ,FM,Gp,GA,Ai,Cp,CM] z)) [CQ,FM,Gp,GA,Ai,Cp,CT] (n (n (n z [CQ,FM,Gp,GA,Ai,Cp,CV] z) [CQ,FM,Gp,GA,Ai,Cp,CZ] z) [CQ,FM,Gp,GA,Ai,Cp,Dk] (n z [CQ,FM,Gp,GA,Ai,Cp,Dy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaaba : t6babaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaabb := (n (n (n (n (n z [CQ,FM,Gp,GA,Ai,Cp,DD] z) [CQ,FM,Gp,GA,Ai,Cp,DG] z) [CQ,FM,Gp,GA,Ai,Cp,DK] (n (n z [CQ,FM,Gp,GA,Ai,Cp,DP] z) [CQ,FM,Gp,GA,Ai,Cp,DS] z)) [CQ,FM,Gp,GA,Ai,Cp,EA] (n (n (n z [CQ,FM,Gp,GA,Ai,Cp,EF] z) [CQ,FM,Gp,GA,Ai,Cp,EO] z) [CQ,FM,Gp,GA,Ai,Cp,Fw] (n (n z [CQ,FM,Gp,GA,Ai,Cp,FB] z) [CQ,FM,Gp,GA,Ai,Cp,FK] z))) [CQ,FM,Gp,GA,Ai,CI,CZ] (n (n (n (n z [CQ,FM,Gp,GA,Ai,CI,DB] z) [CQ,FM,Gp,GA,Ai,CI,DK] z) [CQ,FM,Gp,GA,Ai,DB,El] (n (n z [CQ,FM,Gp,GA,Aj,BJ,Cp] z) [CQ,FM,Gp,GA,Ak,Cp,EF] z)) [CQ,FM,Gp,GA,Al,BJ,Cp] (n (n (n z [CQ,FM,Gp,GA,Ao,BJ,Cp] z) [CQ,FM,Gp,GA,Ar,BJ,Cp] z) [CQ,FM,Gp,GA,AA,BF,Cp] (n z [CQ,FM,Gp,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaabb : t6babaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6babaab := (n t6babaaba [CQ,FM,Gp,GA,Ai,Cp,DB] t6babaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaab : t6babaab.all (blocked 5 t5) = true := by
  simp only [t6babaab, ReplayTree.all, n, ht6babaaba, ht6babaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babaa := (n t6babaaa [CQ,FM,Gp,GA,Ai,BJ,CP] t6babaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babaa : t6babaa.all (blocked 5 t5) = true := by
  simp only [t6babaa, ReplayTree.all, n, ht6babaaa, ht6babaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bababaa := (n (n (n (n (n z [CQ,FM,Gp,GA,AA,Cd,Cp] z) [CQ,FM,Gp,GA,AA,Cp,CZ] z) [CQ,FM,Gp,GA,AA,Cp,DB] (n (n z [CQ,FM,Gp,GA,AA,Cp,DK] z) [CQ,FM,Gp,GA,AA,Cp,EF] z)) [CQ,FM,Gp,GA,AE,BJ,Cp] (n (n (n z [CQ,FM,Gp,GA,Bb,BJ,Cp] z) [CQ,FM,Gp,GA,Be,Cp,EF] z) [CQ,FM,Gp,GA,Bo,Cp,EF] (n (n z [CQ,FM,Gp,GA,Bp,Cp,EF] z) [CQ,FM,Gp,GA,BF,Cp,EA] z))) [CQ,FM,Gp,GA,BJ,Cp,EA] (n (n (n (n z [CQ,FM,Gp,GA,Cp,Dz,EF] z) [CQ,FM,Gp,GA,Cp,EA] z) [CQ,FM,Gp,GA,Cp,EF,EW] (n (n z [CQ,FM,Gp,GB,Ai,BJ,Cp] z) [CQ,FM,Gp,GC,Ai,BJ,Cp] z)) [CQ,FM,Gp,GD,Ai,BJ,Cp] (n (n (n z [CQ,FM,Gp,GE,Ai,BJ,Cp] z) [CQ,FM,Gp,GG,Ai,BJ,Cp] z) [CQ,FM,Gp,GM,Ai,BJ,Cp] (n z [CQ,FM,Gp,GP,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababaa : t6bababaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababab := (n (n (n (n (n z [CQ,FM,Gp,GU,Ai,BJ,Cp] z) [CQ,FM,Gp,GU,Ai,BJ,CI] z) [CQ,FM,Gp,GU,Ai,Cd,Cp] (n (n z [CQ,FM,Gp,GU,Ai,Cp,CZ] z) [CQ,FM,Gp,GU,Ai,Cp,DB] z)) [CQ,FM,Gp,GU,Ai,Cp,DK] (n (n (n z [CQ,FM,Gp,GU,Ai,Cp,EF] z) [CQ,FM,Gp,GU,AA,BJ,Cp] z) [CQ,FM,Gp,Ad,Ai,BJ,Cp] (n (n z [CQ,FM,Gp,Ag,Ai,BJ,Cp] z) [CQ,FM,Gp,Ag,Bo,BJ,Cp] z))) [CQ,FM,Gp,Ag,Bx,BJ,Cp] (n (n (n (n z [CQ,FM,Gp,Ag,BJ,Cp] z) [CQ,FM,Gp,Ah,Ai,BJ,Cp] z) [CQ,FM,Gp,Ai,AH,BJ,Cp] (n (n z [CQ,FM,Gp,Ai,AL,BJ,Cp] z) [CQ,FM,Gp,Ai,AO,BF,Cp] z)) [CQ,FM,Gp,Ai,AO,BJ,Cp] (n (n (n z [CQ,FM,Gp,Ai,AO,BJ,CI] z) [CQ,FM,Gp,Ai,AO,Cd,Cp] z) [CQ,FM,Gp,Ai,AO,Cp,CZ] (n z [CQ,FM,Gp,Ai,AO,Cp,DB] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababab : t6bababab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababa := (n t6bababaa [CQ,FM,Gp,GU,Ai,BF,Cp] t6bababab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababa : t6bababa.all (blocked 5 t5) = true := by
  simp only [t6bababa, ReplayTree.all, n, ht6bababaa, ht6bababab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bababba := (n (n (n (n (n z [CQ,FM,Gp,Ai,AO,Cp,EF] z) [CQ,FM,Gp,Ai,AZ,BJ,Cp] z) [CQ,FM,Gp,Ai,Bm,BJ,Cp] (n (n z [CQ,FM,Gp,Ai,Bo,BF,Cp] z) [CQ,FM,Gp,Ai,Bo,BJ,Cp] z)) [CQ,FM,Gp,Ai,Bo,BJ,CI] (n (n (n z [CQ,FM,Gp,Ai,Bo,Cd,Cp] z) [CQ,FM,Gp,Ai,Bo,Cp,CZ] z) [CQ,FM,Gp,Ai,Bo,Cp,DB] (n (n z [CQ,FM,Gp,Ai,Bo,Cp,DK] z) [CQ,FM,Gp,Ai,Bo,Cp,EF] z))) [CQ,FM,Gp,Ai,Bp,BJ,El] (n (n (n (n z [CQ,FM,Gp,Ai,Bs,BJ,Cp] z) [CQ,FM,Gp,Ai,Bw,BJ,Cp] z) [CQ,FM,Gp,Ai,Bx,BF,Cp] (n (n z [CQ,FM,Gp,Ai,Bx,BJ,Cp] z) [CQ,FM,Gp,Ai,Bx,BJ,CI] z)) [CQ,FM,Gp,Ai,Bx,Cd,Cp] (n (n (n z [CQ,FM,Gp,Ai,Bx,Cp,CZ] z) [CQ,FM,Gp,Ai,Bx,Cp,DB] z) [CQ,FM,Gp,Ai,Bx,Cp,DK] (n z [CQ,FM,Gp,Ai,Bx,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababba : t6bababba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababbb := (n (n (n (n (n z [CQ,FM,Gp,Ai,BF,Cp,DR] z) [CQ,FM,Gp,Ai,BF,Cp,El] z) [CQ,FM,Gp,Ai,BJ,Cp,DR] (n (n z [CQ,FM,Gp,Ai,BJ,Cp,Eh] z) [CQ,FM,Gp,Ai,BJ,Cp,El] z)) [CQ,FM,Gp,Ai,BJ,Cp,Ev] (n (n (n z [CQ,FM,Gp,Ai,BJ,Cp,Fs] z) [CQ,FM,Gp,Ai,BJ,Cp,Fz] z) [CQ,FM,Gp,Ai,BJ,Cp,FH] (n z [CQ,FM,Gp,Ai,BJ,Cv,El] z))) [CQ,FM,Gp,Ai,BJ,CI,El] (n (n (n (n z [CQ,FM,Gp,Ai,BJ,Do,El] z) [CQ,FM,Gp,Ai,BJ,Dz,El] z) [CQ,FM,Gp,Ai,BJ,DB,El] (n (n z [CQ,FM,Gp,Ai,BJ,Eh] z) [CQ,FM,Gp,Ai,BJ,El,EW] z)) [CQ,FM,Gp,Ai,Cd,Cp,El] (n (n (n z [CQ,FM,Gp,Ai,Cp,CZ,El] z) [CQ,FM,Gp,Ai,Cp,DB,El] z) [CQ,FM,Gp,Ai,Cp,DK,El] (n z [CQ,FM,Gp,Ai,Cp,El,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababbb : t6bababbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bababb := (n t6bababba [CQ,FM,Gp,Ai,BE,BJ,Cp] t6bababbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bababb : t6bababb.all (blocked 5 t5) = true := by
  simp only [t6bababb, ReplayTree.all, n, ht6bababba, ht6bababbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babab := (n t6bababa [CQ,FM,Gp,Ai,AO,Cp,DK] t6bababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babab : t6babab.all (blocked 5 t5) = true := by
  simp only [t6babab, ReplayTree.all, n, ht6bababa, ht6bababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6baba := (n t6babaa [CQ,FM,Gp,GA,AA,BJ,CI] t6babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6baba : t6baba.all (blocked 5 t5) = true := by
  simp only [t6baba, ReplayTree.all, n, ht6babaa, ht6babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbaaa := (n (n (n (n (n z [CQ,FM,Gp,AA,AO,BJ,Cp] z) [CQ,FM,Gp,AA,Bo,BJ,Cp] z) [CQ,FM,Gp,AA,Bx,BJ,Cp] (n (n z [CQ,FM,Gp,Bo,BJ,Cp,EF] z) [CQ,FM,Gp,Bo,Cp,EF] z)) [CQ,FM,Gq,GA,Ai,BJ,Cp] (n (n (n z [CQ,FM,Gr,GA,Ai,Cp,DK] z) [CQ,FM,Gr,GU,Ai,Cp,DB] z) [CQ,FM,Gr,Ai,Bo,Cd,Cp] (n (n z [CQ,FM,Gr,Ai,Bx,BJ,Cp] z) [CQ,FM,Gs,GA,Ai,BJ,Cp] z))) [CQ,FM,Gt,GA,Ai,Cp,DK] (n (n (n (n z [CQ,FM,Gt,Ai,Bx,BJ,Cp] z) [CQ,FM,Gv,Ai,Bm,Cd,Cp] z) [CQ,FM,Gv,Ai,Bw,BJ,Cp] (n (n z [CQ,FM,GA,GU,Ai,Cp,Dy] z) [CQ,FM,GA,Ai,Bm,Cd,Cp] z)) [CQ,FM,GA,Ai,Bo,Cp,DK] (n (n (n z [CQ,FM,GA,Ai,Bw,BJ,Cp] z) [CQ,FM,GA,Ai,Bx,Cp,DB] z) [CQ,FM,GA,Ai,Bx,Cp,DK] (n z [CQ,FM,GA,Ai,BF,Cp,DG] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaaa : t6babbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbaab := (n (n (n (n (n z [CQ,FM,GA,Ai,BW,Cp,Dy] z) [CQ,FM,GA,Ai,BW,Cp,DG] z) [CQ,FM,GA,Ai,Cd,Cp,Dy] (n (n z [CQ,FM,GA,Ai,Cp,Dy,DG] z) [CQ,FM,GA,Ai,Cp,Dz,DK] z)) [CQ,FM,GA,Ai,Cp,DG] (n (n (n z [CQ,FM,GA,Ai,Cp,DH,DK] z) [CQ,FM,GP,Ai,Bm,BJ,Cp] z) [CQ,FM,GP,Ai,Bw,BJ,Cp] (n (n z [CQ,FM,GU,Ai,Bm,BJ,Cp] z) [CQ,FM,GU,Ai,Bo,Cp,DB] z))) [CQ,FM,GU,Ai,Bx,Cp,DB] (n (n (n (n z [CQ,FM,GU,Ai,BF,Cp,Dy] z) [CQ,FM,GU,Ai,BJ,Cp,Dy] z) [CQ,FM,GU,Ai,Cp,Dy] (n (n z [CQ,FM,GU,Ai,Cp,Dz,DB] z) [CQ,FM,Ai,Bm,Bw,BJ,Cp] z)) [CQ,FM,Ai,Bm,BJ,Cd,Cp] (n (n (n z [CQ,FM,Ai,Bm,Cd,Cp] z) [CQ,FM,Ai,Bo,Bp,Cd,Cp] z) [CQ,FM,Ai,Bo,Bx,Cp,DB] (n z [CQ,FM,Ai,Bo,BJ,Cp,DK] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaab : t6babbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbaa := (n t6babbaaa [CQ,FM,GA,Ai,BJ,Cp,DG] t6babbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaa : t6babbaa.all (blocked 5 t5) = true := by
  simp only [t6babbaa, ReplayTree.all, n, ht6babbaaa, ht6babbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbaba := (n (n (n (n (n z [CQ,FM,Ai,Bo,Cd,Cp,DK] z) [CQ,FM,Ai,Bo,Cp,DB,DK] z) [CQ,FM,Ai,Bo,Cp,DK] (n (n z [CQ,FM,Ai,Bp,Bx,BJ,Cp] z) [CQ,FM,Ai,Bw,BJ,Cp] z)) [CQ,FM,Ai,Bx,By,BJ,Cp] (n (n (n z [CQ,FM,Ai,Bx,BJ,Cp,DB] z) [CQ,FM,Ai,Bx,BJ,Cp,DK] z) [CQ,FM,Ai,Bx,Cp,DB] (n (n z [CQ,FM,Ai,Bx,Cp,DK] z) [CQ,FN,Gg,GA,Ai,Cd,Cp] z))) [CQ,FN,Gg,GU,Ai,BJ,Cp] (n (n (n (n z [CQ,FN,Gp,GA,Ai,BJ,Cp] z) [CQ,FP,Gg,GA,Ai,Cd,Cp] z) [CQ,FP,Gg,GU,Ai,BJ,Cp] (n (n z [CQ,FQ,Gg,GA,Ai,Cd,Cp] z) [CQ,FQ,Gg,GU,Ai,BJ,Cp] z)) [CQ,FQ,Gp,GA,Ai,BJ,Cp] (n (n (n z [CQ,FR,Gg,GA,Ai,Cd,Cp] z) [CQ,FR,Gg,GU,Ai,BJ,Cp] z) [CQ,FT,Gg,GA,Ai,Cp,CZ] (n z [CQ,FT,Gg,Ai,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbaba : t6babbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbabb := (n (n (n (n (n z [CQ,FW,Gg,GA,Ai,BF,Cp] z) [CQ,FW,Gg,GA,Ai,BJ,Cp] z) [CQ,FW,Gg,GA,Ai,BJ,Cy] (n (n z [CQ,FW,Gg,GA,Ai,BJ,CI] z) [CQ,FW,Gg,GA,Ai,BJ,El] z)) [CQ,FW,Gg,GA,Ai,Ca,Cp] (n (n (n z [CQ,FW,Gg,GA,Ai,Cd,Cp] z) [CQ,FW,Gg,GA,Ai,Cp,CZ] z) [CQ,FW,Gg,GA,Ai,Cp,Dh] (n z [CQ,FW,Gg,GA,Ai,Cp,DB] z))) [CQ,FW,Gg,GA,Ai,Cp,EF] (n (n (n (n z [CQ,FW,Gg,GA,Ar,BJ,Cp] z) [CQ,FW,Gg,GA,AA,BJ,Cp] z) [CQ,FW,Gg,GA,BJ,Cp,EF] (n (n z [CQ,FW,Gg,GA,Cp,EF] z) [CQ,FW,Gg,GM,Ai,BJ,Cp] z)) [CQ,FW,Gg,GU,Ai,BJ,Cp] (n (n (n z [CQ,FW,Gg,Ai,AO,BJ,Cp] z) [CQ,FW,Gg,Ai,AT,BJ,Cp] z) [CQ,FW,Gg,Ai,Bo,BJ,Cp] (n z [CQ,FW,Gg,Ai,BJ,Cp,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbabb : t6babbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbab := (n t6babbaba [CQ,FW,Gg,Gv,Ai,BJ,Cp] t6babbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbab : t6babbab.all (blocked 5 t5) = true := by
  simp only [t6babbab, ReplayTree.all, n, ht6babbaba, ht6babbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babba := (n t6babbaa [CQ,FM,Ai,Bo,Cd,Cp,DB] t6babbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babba : t6babba.all (blocked 5 t5) = true := by
  simp only [t6babba, ReplayTree.all, n, ht6babbaa, ht6babbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbbaa := (n (n (n (n (n z [CQ,FW,Gm,GA,Ai,BJ,Cp] z) [CQ,FW,Gp,GA,Ai,BJ,Cp] z) [CQ,FX,Gb,Gg,GA,Cp,EF] (n (n z [CQ,FX,Gb,Gg,Ai,BJ,El] z) [CQ,FX,Gg,GA,Ai,Cp,Dk] z)) [CQ,FX,Gg,GU,Ai,Cp,CZ] (n (n (n z [CQ,FX,Gg,Ai,AO,Cd,Cp] z) [CQ,FX,Gg,Ai,AZ,BJ,Cp] z) [CQ,FX,Gp,GA,Ai,Cp,CZ] (n (n z [CQ,FX,Gp,Ai,AO,BJ,Cp] z) [CQ,FY,Gg,GA,Ai,BJ,Cp] z))) [CQ,FZ,Gg,GA,Ai,BJ,Cp] (n (n (n (n z [CQ,Gb,Gg,Gv,Ai,Cp,CZ] z) [CQ,Gb,Gg,Gv,Be,BJ,Cp] z) [CQ,Gb,Gg,GA,Ai,BF,Do] (n (n z [CQ,Gb,Gg,GA,Ai,BJ,Dl] z) [CQ,Gb,Gg,GA,Ai,Cp,CT] z)) [CQ,Gb,Gg,GA,Ai,Cp,CV] (n (n (n z [CQ,Gb,Gg,GA,Ai,Cp,CZ] z) [CQ,Gb,Gg,GA,Ai,Cp,Fw] z) [CQ,Gb,Gg,GA,Ai,CI,CZ] (n z [CQ,Gb,Gg,GA,AA,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbaa : t6babbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbbab := (n (n (n (n (n z [CQ,Gb,Gg,GA,Bb,BJ,Cp] z) [CQ,Gb,Gg,GA,Be,Cp,EF] z) [CQ,Gb,Gg,GA,Cp,CZ,EF] (n (n z [CQ,Gb,Gg,GA,Cp,Do,EF] z) [CQ,Gb,Gg,GA,Cp,EF,Fw] z)) [CQ,Gb,Gg,GU,Ai,Cp,CZ] (n (n (n z [CQ,Gb,Gg,Ai,AH,BJ,Cp] z) [CQ,Gb,Gg,Ai,AL,BJ,Cp] z) [CQ,Gb,Gg,Ai,AO,BF,Cp] (n (n z [CQ,Gb,Gg,Ai,AO,BJ,Cp] z) [CQ,Gb,Gg,Ai,AO,BJ,CI] z))) [CQ,Gb,Gg,Ai,AO,BJ,El] (n (n (n (n z [CQ,Gb,Gg,Ai,AO,Cd,Cp] z) [CQ,Gb,Gg,Ai,AO,Cp,CZ] z) [CQ,Gb,Gg,Ai,AO,Cp,Dk] (n (n z [CQ,Gb,Gg,Ai,AO,Cp,DB] z) [CQ,Gb,Gg,Ai,AO,Cp,EF] z)) [CQ,Gb,Gg,Ai,AZ,Cp,CZ] (n (n (n z [CQ,Gb,Gg,Ai,Be,BJ,El] z) [CQ,Gb,Gg,Ai,Bo,Cp,CZ] z) [CQ,Gb,Gg,Ai,BJ,Cp,Fs] (n z [CQ,Gb,Gg,Ai,BJ,CZ,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbab : t6babbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbba := (n t6babbbaa [CQ,Gb,Gg,GA,AO,Cp,EF] t6babbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbba : t6babbba.all (blocked 5 t5) = true := by
  simp only [t6babbba, ReplayTree.all, n, ht6babbbaa, ht6babbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbbba := (n (n (n (n (n z [CQ,Gb,Gg,Ai,BJ,El,Fs] z) [CQ,Gb,Gg,Ai,Cp,CZ,El] z) [CQ,Gb,Gg,AA,AO,BJ,Cp] (n (n z [CQ,Gc,Gg,GA,Ai,Cd,Cp] z) [CQ,Gc,Gg,GU,Ai,BJ,Cp] z)) [CQ,Gc,Gp,GA,Ai,BJ,Cp] (n (n (n z [CQ,Ge,Gg,GA,Ai,Cd,Cp] z) [CQ,Ge,Gg,GU,Ai,BJ,Cp] z) [CQ,Ge,Gp,GA,Ai,BJ,Cp] (n (n z [CQ,Gg,Gk,GU,Ai,Cp,CZ] z) [CQ,Gg,Gk,Ai,AO,Cd,Cp] z))) [CQ,Gg,Gm,GA,Ai,Cp,CZ] (n (n (n (n z [CQ,Gg,Gm,Ai,AO,BJ,Cp] z) [CQ,Gg,Gp,Gv,Ai,Cp,CZ] z) [CQ,Gg,Gp,GA,Ai,Cp,CV] (n (n z [CQ,Gg,Gp,GA,Ai,Cp,CZ] z) [CQ,Gg,Gp,GA,Ai,CI,CZ] z)) [CQ,Gg,Gp,GA,AA,Cp,CZ] (n (n (n z [CQ,Gg,Gp,GA,AO,Cp,EF] z) [CQ,Gg,Gp,GA,Cp,CZ,EF] z) [CQ,Gg,Gp,GU,Ai,Cp,CZ] (n z [CQ,Gg,Gp,Ai,AL,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbba : t6babbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbbbb := (n (n (n (n (n z [CQ,Gg,Gp,Ai,AO,BJ,Cp] z) [CQ,Gg,Gp,Ai,AO,BJ,CI] z) [CQ,Gg,Gp,Ai,AO,BJ,El] (n (n z [CQ,Gg,Gp,Ai,AO,Cd,Cp] z) [CQ,Gg,Gp,Ai,AO,Cp,CZ] z)) [CQ,Gg,Gp,Ai,AO,Cp,DB] (n (n (n z [CQ,Gg,Gp,Ai,AO,Cp,DK] z) [CQ,Gg,Gp,Ai,AO,Cp,EF] z) [CQ,Gg,Gp,Ai,Bo,Cp,CZ] (n z [CQ,Gg,Gp,Ai,Bx,Cp,CZ] z))) [CQ,Gg,Gp,Ai,BJ,CZ,El] (n (n (n (n z [CQ,Gg,Gp,Ai,Cp,CZ,El] z) [CQ,Gg,Gp,AA,AO,BJ,Cp] z) [CQ,Gg,Gr,GU,Ai,Cp,CZ] (n (n z [CQ,Gg,Gr,Ai,AO,Cd,Cp] z) [CQ,Gg,Gu,GA,Ai,Cp,CZ] z)) [CQ,Gg,Gu,Ai,AO,BJ,Cp] (n (n (n z [CQ,Gg,Gv,GP,Ai,Cp,CZ] z) [CQ,Gg,Gv,GU,Ai,Cp,CZ] z) [CQ,Gg,Gv,Ai,AL,Cd,Cp] (n z [CQ,Gg,Gv,Ai,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbbb : t6babbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6babbbb := (n t6babbbba [CQ,Gg,Gp,Ai,AO,BF,Cp] t6babbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbbb : t6babbbb.all (blocked 5 t5) = true := by
  simp only [t6babbbb, ReplayTree.all, n, ht6babbbba, ht6babbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babbb := (n t6babbba [CQ,Gb,Gg,Ai,BJ,Do,El] t6babbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babbb : t6babbb.all (blocked 5 t5) = true := by
  simp only [t6babbb, ReplayTree.all, n, ht6babbba, ht6babbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6babb := (n t6babba [CQ,FW,Gg,Ai,BJ,El] t6babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6babb : t6babb.all (blocked 5 t5) = true := by
  simp only [t6babb, ReplayTree.all, n, ht6babba, ht6babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bab := (n t6baba [CQ,FM,Gp,Ai,DB,El] t6babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bab : t6bab.all (blocked 5 t5) = true := by
  simp only [t6bab, ReplayTree.all, n, ht6baba, ht6babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6ba := (n t6baa [CQ,FM,Gm,GA,Ar,BJ,Cp] t6bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6ba : t6ba.all (blocked 5 t5) = true := by
  simp only [t6ba, ReplayTree.all, n, ht6baa, ht6bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaaaaa := (n (n (n (n (n z [CQ,Gg,Gv,Ai,Cp,CZ,Dk] z) [CQ,Gg,GA,GM,Ai,Cp,CZ] z) [CQ,Gg,GA,GP,Ai,Cp,CZ] (n (n z [CQ,Gg,GA,GU,Ai,Cp,CV] z) [CQ,Gg,GA,GU,Ai,Cp,CZ] z)) [CQ,Gg,GA,GU,Ai,CI,CZ] (n (n (n z [CQ,Gg,GA,GU,AA,Cp,CZ] z) [CQ,Gg,GA,GU,AO,Cp,EF] z) [CQ,Gg,GA,GU,Cp,CZ,EF] (n (n z [CQ,Gg,GA,Ai,AL,Cd,Cp] z) [CQ,Gg,GA,Ai,AO,BW,Cp] z))) [CQ,Gg,GA,Ai,AO,Ca,Cp] (n (n (n (n z [CQ,Gg,GA,Ai,AO,Cd,Cp] z) [CQ,Gg,GA,Ai,AO,Cd,CI] z) [CQ,Gg,GA,Ai,AO,Cp,Dk] (n (n z [CQ,Gg,GA,Ai,AO,Cp,DK] z) [CQ,Gg,GA,Ai,AT,BJ,Cp] z)) [CQ,Gg,GA,Ai,AZ,Cp,CZ] (n (n (n z [CQ,Gg,GA,Ai,Be,Cp,Dk] z) [CQ,Gg,GA,Ai,Bx,Cp,CZ] z) [CQ,Gg,GA,Ai,BJ,Cp,Dh] (n z [CQ,Gg,GA,Ai,BW,Cp,CV] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaaa : t6bbaaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaaab := (n (n (n (n (n z [CQ,Gg,GA,Ai,Ca,Cp,CZ] z) [CQ,Gg,GA,Ai,Ca,Cp,Dh] z) [CQ,Gg,GA,Ai,Cd,Cp,CV] (n (n z [CQ,Gg,GA,Ai,Cd,Cp,CZ] z) [CQ,Gg,GA,Ai,Cd,Cp,Fj] z)) [CQ,Gg,GA,Ai,Cd,CI,CZ] (n (n (n z [CQ,Gg,GA,Ai,Cd,CZ,El] z) [CQ,Gg,GA,Ai,Cp,CV,Dg] z) [CQ,Gg,GA,Ai,Cp,CZ,Dh] (n (n z [CQ,Gg,GA,Ai,Cp,CZ,Dk] z) [CQ,Gg,GA,Ai,Cp,CZ,DK] z))) [CQ,Gg,GA,Ai,Cp,CZ,DP] (n (n (n (n z [CQ,Gg,GA,Ai,Cp,CZ,Ed] z) [CQ,Gg,GA,Ai,Cp,CZ,Fp] z) [CQ,Gg,GA,Ai,Cp,Dh] (n (n z [CQ,Gg,GA,Ai,Cp,Di,Dk] z) [CQ,Gg,GA,Ai,Cp,Dk,Do] z)) [CQ,Gg,GA,Ai,Cp,Dk,Dq] (n (n (n z [CQ,Gg,GA,Ai,Cp,Dk,Fj] z) [CQ,Gg,GA,Ai,Cp,Dk,Fw] z) [CQ,Gg,GA,Ai,CI,CZ,Dk] (n z [CQ,Gg,GA,AA,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaab : t6bbaaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaaa := (n t6bbaaaaa [CQ,Gg,GA,Ai,BW,Cp,CZ] t6bbaaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaa : t6bbaaaa.all (blocked 5 t5) = true := by
  simp only [t6bbaaaa, ReplayTree.all, n, ht6bbaaaaa, ht6bbaaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaaaba := (n (n (n (n (n z [CQ,Gg,GA,AA,Cp,CZ,Dk] z) [CQ,Gg,GA,AO,AZ,Cp,EF] z) [CQ,Gg,GA,AO,Cd,Cp,EF] (n (n z [CQ,Gg,GA,Cd,Cp,CZ,EF] z) [CQ,Gg,GA,Cp,CZ,Dk,EF] z)) [CQ,Gg,GM,Ai,AO,BJ,Cp] (n (n (n z [CQ,Gg,GM,Ai,AT,BJ,Cp] z) [CQ,Gg,GM,Ai,BJ,Cp,CZ] z) [CQ,Gg,GM,Ai,Cp,CZ] (n (n z [CQ,Gg,GP,Ai,AL,BJ,Cp] z) [CQ,Gg,GP,Ai,AO,BJ,Cp] z))) [CQ,Gg,GP,Ai,BJ,Cp,CZ] (n (n (n (n z [CQ,Gg,GP,Ai,Cp,CZ] z) [CQ,Gg,GU,GU,Ai,Cp,CZ] z) [CQ,Gg,GU,GZ,Ai,Cp,CZ] (n (n z [CQ,Gg,GU,Hc,Ai,Cp,CZ] z) [CQ,Gg,GU,Ai,Ak,Cp,CZ] z)) [CQ,Gg,GU,Ai,Au,Cp,CZ] (n (n (n z [CQ,Gg,GU,Ai,Av,Cp,CZ] z) [CQ,Gg,GU,Ai,AA,Cp,CZ] z) [CQ,Gg,GU,Ai,AL,BJ,Cp] (n z [CQ,Gg,GU,Ai,AO,BF,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaaba : t6bbaaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaabb := (n (n (n (n (n z [CQ,Gg,GU,Ai,AO,BJ,CI] z) [CQ,Gg,GU,Ai,AO,BJ,El] z) [CQ,Gg,GU,Ai,AO,Cd,Cp] (n (n z [CQ,Gg,GU,Ai,AO,Cp,CZ] z) [CQ,Gg,GU,Ai,AO,Cp,DB] z)) [CQ,Gg,GU,Ai,AO,Cp,EF] (n (n (n z [CQ,Gg,GU,Ai,AZ,Cp,CZ] z) [CQ,Gg,GU,Ai,Be,Cp,CZ] z) [CQ,Gg,GU,Ai,Bo,Cp,CZ] (n (n z [CQ,Gg,GU,Ai,Bp,Cp,CZ] z) [CQ,Gg,GU,Ai,Bx,Cp,CZ] z))) [CQ,Gg,GU,Ai,BF,Cp,CV] (n (n (n (n z [CQ,Gg,GU,Ai,BF,Cp,CZ] z) [CQ,Gg,GU,Ai,BJ,Cp,CV] z) [CQ,Gg,GU,Ai,BJ,Cp,CZ] (n (n z [CQ,Gg,GU,Ai,BJ,Cp,Fj] z) [CQ,Gg,GU,Ai,BJ,CI,CZ] z)) [CQ,Gg,GU,Ai,BJ,CZ,El] (n (n (n z [CQ,Gg,GU,Ai,Cd,Cp,CZ] z) [CQ,Gg,GU,Ai,Cl,Cp,CZ] z) [CQ,Gg,GU,Ai,Cp,Cv,CZ] (n z [CQ,Gg,GU,Ai,Cp,CA,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaabb : t6bbaaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaab := (n t6bbaaaba [CQ,Gg,GU,Ai,AO,BJ,Cp] t6bbaaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaab : t6bbaaab.all (blocked 5 t5) = true := by
  simp only [t6bbaaab, ReplayTree.all, n, ht6bbaaaba, ht6bbaaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaaa := (n t6bbaaaa [CQ,Gg,GA,AA,Cd,Cp,CZ] t6bbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaa : t6bbaaa.all (blocked 5 t5) = true := by
  simp only [t6bbaaa, ReplayTree.all, n, ht6bbaaaa, ht6bbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaabaa := (n (n (n (n (n z [CQ,Gg,GU,Ai,Cp,CV] z) [CQ,Gg,GU,Ai,Cp,CZ] z) [CQ,Gg,GU,Ai,Cp,CZ,CZ] (n (n z [CQ,Gg,GU,Ai,Cp,CZ,Di] z) [CQ,Gg,GU,Ai,Cp,CZ,Dk] z)) [CQ,Gg,GU,Ai,Cp,CZ,Do] (n (n (n z [CQ,Gg,GU,Ai,Cp,CZ,Dq] z) [CQ,Gg,GU,Ai,Cp,CZ,Dz] z) [CQ,Gg,GU,Ai,Cp,CZ,DB] (n (n z [CQ,Gg,GU,Ai,Cp,CZ,DD] z) [CQ,Gg,GU,Ai,Cp,CZ,DU] z))) [CQ,Gg,GU,Ai,Cp,CZ,Ed] (n (n (n (n z [CQ,Gg,GU,Ai,Cp,CZ,El] z) [CQ,Gg,GU,Ai,Cp,CZ,Ev] z) [CQ,Gg,GU,Ai,Cp,CZ,EF] (n (n z [CQ,Gg,GU,Ai,Cp,CZ,EW] z) [CQ,Gg,GU,Ai,Cp,CZ,Fj] z)) [CQ,Gg,GU,Ai,Cp,CZ,Fp] (n (n (n z [CQ,Gg,GU,Ai,Cp,CZ,Fw] z) [CQ,Gg,GU,Ai,CI,CZ] z) [CQ,Gg,GU,AA,AO,BJ,Cp] (n z [CQ,Gg,GU,AA,BJ,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabaa : t6bbaabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaabab := (n (n (n (n (n z [CQ,Gg,GU,AO,BJ,Cp,EF] z) [CQ,Gg,GU,AO,Cp,EF] z) [CQ,Gg,GZ,Ai,AO,Cd,Cp] (n (n z [CQ,Gg,Ai,Ak,AO,Cd,Cp] z) [CQ,Gg,Ai,Au,AO,Cd,Cp] z)) [CQ,Gg,Ai,AA,AO,Cd,Cp] (n (n (n z [CQ,Gg,Ai,AL,AX,BJ,Cp] z) [CQ,Gg,Ai,AL,BJ,Cd,Cp] z) [CQ,Gg,Ai,AL,Cd,Cp] (n (n z [CQ,Gg,Ai,AO,AO,Cd,Cp] z) [CQ,Gg,Ai,AO,AT,BJ,Cp] z))) [CQ,Gg,Ai,AO,AV,Cd,Cp] (n (n (n (n z [CQ,Gg,Ai,AO,AZ,BF,Cp] z) [CQ,Gg,Ai,AO,AZ,BJ,Cp] z) [CQ,Gg,Ai,AO,AZ,BJ,CI] (n (n z [CQ,Gg,Ai,AO,AZ,BJ,El] z) [CQ,Gg,Ai,AO,AZ,Cd,Cp] z)) [CQ,Gg,Ai,AO,AZ,Cp,CZ] (n (n (n z [CQ,Gg,Ai,AO,AZ,Cp,DB] z) [CQ,Gg,Ai,AO,AZ,Cp,EF] z) [CQ,Gg,Ai,AO,Be,Cd,Cp] (n z [CQ,Gg,Ai,AO,Bg,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabab : t6bbaabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaaba := (n t6bbaabaa [CQ,Gg,GU,AA,Cp,CZ] t6bbaabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaaba : t6bbaaba.all (blocked 5 t5) = true := by
  simp only [t6bbaaba, ReplayTree.all, n, ht6bbaabaa, ht6bbaabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaabba := (n (n (n (n (n z [CQ,Gg,Ai,AO,Bp,Cd,Cp] z) [CQ,Gg,Ai,AO,Bs,Cd,Cp] z) [CQ,Gg,Ai,AO,Bx,BJ,Cp] (n (n z [CQ,Gg,Ai,AO,BE,BJ,Cp] z) [CQ,Gg,Ai,AO,BF,BW,Cp] z)) [CQ,Gg,Ai,AO,BF,Cd,Cp] (n (n (n z [CQ,Gg,Ai,AO,BJ,BW,Cp] z) [CQ,Gg,Ai,AO,BJ,Ca,Cp] z) [CQ,Gg,Ai,AO,BJ,Cd,Cp] (n (n z [CQ,Gg,Ai,AO,BJ,Cd,CI] z) [CQ,Gg,Ai,AO,BJ,Cd,El] z))) [CQ,Gg,Ai,AO,BJ,Cp,Dk] (n (n (n (n z [CQ,Gg,Ai,AO,BJ,Cp,DK] z) [CQ,Gg,Ai,AO,BJ,Cp,Ed] z) [CQ,Gg,Ai,AO,BJ,Cp,Fp] (n (n z [CQ,Gg,Ai,AO,BW,Cp] z) [CQ,Gg,Ai,AO,Ca,Cp] z)) [CQ,Gg,Ai,AO,Cd,Cd,Cp] (n (n (n z [CQ,Gg,Ai,AO,Cd,Cl,Cp] z) [CQ,Gg,Ai,AO,Cd,Cn,Cp] z) [CQ,Gg,Ai,AO,Cd,Cp] (n z [CQ,Gg,Ai,AO,Cd,Cp,Cv] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabba : t6bbaabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaabbb := (n (n (n (n (n z [CQ,Gg,Ai,AO,Cd,Cp,CD] z) [CQ,Gg,Ai,AO,Cd,Cp,CI] z) [CQ,Gg,Ai,AO,Cd,Cp,CZ] (n (n z [CQ,Gg,Ai,AO,Cd,Cp,Dk] z) [CQ,Gg,Ai,AO,Cd,Cp,Do] z)) [CQ,Gg,Ai,AO,Cd,Cp,Dz] (n (n (n z [CQ,Gg,Ai,AO,Cd,Cp,DB] z) [CQ,Gg,Ai,AO,Cd,Cp,DK] z) [CQ,Gg,Ai,AO,Cd,Cp,DU] (n z [CQ,Gg,Ai,AO,Cd,Cp,Ed] z))) [CQ,Gg,Ai,AO,Cd,Cp,El] (n (n (n (n z [CQ,Gg,Ai,AO,Cd,Cp,EF] z) [CQ,Gg,Ai,AO,Cd,Cp,EO] z) [CQ,Gg,Ai,AO,Cd,Cp,EW] (n (n z [CQ,Gg,Ai,AO,Cd,Cp,Fj] z) [CQ,Gg,Ai,AO,Cd,Cp,Fp] z)) [CQ,Gg,Ai,AO,Cd,Cp,Fs] (n (n (n z [CQ,Gg,Ai,AO,Cd,CI] z) [CQ,Gg,Ai,AO,Cp,CZ,Dk] z) [CQ,Gg,Ai,AO,Cp,Dk] (n z [CQ,Gg,Ai,AO,Cp,DB,DK] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabbb : t6bbaabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbaabb := (n t6bbaabba [CQ,Gg,Ai,AO,Cd,Cp,CA] t6bbaabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaabb : t6bbaabb.all (blocked 5 t5) = true := by
  simp only [t6bbaabb, ReplayTree.all, n, ht6bbaabba, ht6bbaabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaab := (n t6bbaaba [CQ,Gg,Ai,AO,Bo,Cd,Cp] t6bbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaab : t6bbaab.all (blocked 5 t5) = true := by
  simp only [t6bbaab, ReplayTree.all, n, ht6bbaaba, ht6bbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaa := (n t6bbaaa [CQ,Gg,GU,Ai,Cp,CI,CZ] t6bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaa : t6bbaa.all (blocked 5 t5) = true := by
  simp only [t6bbaa, ReplayTree.all, n, ht6bbaaa, ht6bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabaaa := (n (n (n (n (n z [CQ,Gg,Ai,AT,BJ,Cp] z) [CQ,Gg,Ai,AV,AZ,BJ,Cp] z) [CQ,Gg,Ai,AZ,Be,BJ,Cp] (n (n z [CQ,Gg,Ai,AZ,Bg,BJ,Cp] z) [CQ,Gg,Ai,AZ,BJ,Cp,CZ] z)) [CQ,Gg,Ai,AZ,BJ,Cp,Do] (n (n (n z [CQ,Gg,Ai,AZ,BJ,Cp,Fj] z) [CQ,Gg,Ai,AZ,BJ,Cp,Fs] z) [CQ,Gg,Ai,AZ,Cp,CZ] (n (n z [CQ,Gg,Ai,Bo,Bx,Cp,CZ] z) [CQ,Gg,Ai,Bo,Cd,Cp,CZ] z))) [CQ,Gg,Ai,Bo,Cp,CZ,Dk] (n (n (n (n z [CQ,Gg,Ai,Bx,BJ,Cp,CZ] z) [CQ,Gg,Ai,Bx,Cp,CZ] z) [CQ,Gg,Ai,BJ,Cd,CZ,El] (n (n z [CQ,Gg,Ai,BJ,CZ,Dk,El] z) [CQ,Gg,Ai,Cd,Cp,CZ,El] z)) [CQ,Gg,Ai,Cd,CZ,El] (n (n (n z [CQ,Gg,Ai,Cp,CZ,Dk,El] z) [CQ,Gg,AA,AO,AZ,BJ,Cp] z) [CQ,Gg,AA,AO,BJ,Cd,Cp] (n z [CQ,Gg,AA,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabaaa : t6bbabaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabaab := (n (n (n (n (n z [CQ,Gk,Gp,Ai,AO,BJ,Cp] z) [CQ,Gm,GA,Ai,AO,BJ,Cp] z) [CQ,Gm,GA,Ai,BJ,Cp,CZ] (n (n z [CQ,Gm,GA,Ai,Cp,CZ] z) [CQ,Gm,Ai,AO,BJ,Cp] z)) [CQ,Gp,Gr,GA,Ai,Cp,CZ] (n (n (n z [CQ,Gp,Gr,Ai,AO,BJ,Cp] z) [CQ,Gp,Gv,Ai,AL,BJ,Cp] z) [CQ,Gp,GA,Ai,AL,BJ,Cp] (n (n z [CQ,Gp,GA,Ai,AO,Cp,CZ] z) [CQ,Gp,GA,Ai,AO,Cp,DB] z))) [CQ,Gp,GA,Ai,Be,Cp,CZ] (n (n (n (n z [CQ,Gp,GA,Ai,Bo,Cp,CZ] z) [CQ,Gp,GA,Ai,Bp,Cp,CZ] z) [CQ,Gp,GA,Ai,BF,Cp,CV] (n (n z [CQ,Gp,GA,Ai,BJ,Cp,CV] z) [CQ,Gp,GA,Ai,Cp,CV] z)) [CQ,Gp,GA,Ai,Cp,CZ,Do] (n (n (n z [CQ,Gp,GA,Ai,Cp,CZ,Dz] z) [CQ,Gp,Ai,AL,BJ,Cp] z) [CQ,Gp,Ai,AO,Be,BJ,Cp] (n z [CQ,Gp,Ai,AO,Bp,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabaab : t6bbabaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabaa := (n t6bbabaaa [CQ,Gk,Gp,GA,Ai,Cp,CZ] t6bbabaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabaa : t6bbabaa.all (blocked 5 t5) = true := by
  simp only [t6bbabaa, ReplayTree.all, n, ht6bbabaaa, ht6bbabaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbababa := (n (n (n (n (n z [CQ,Gp,Ai,AO,BJ,Cp,Do] z) [CQ,Gp,Ai,AO,BJ,Cp,Dz] z) [CQ,Gp,Ai,AO,BJ,Cp,DB] (n (n z [CQ,Gp,Ai,AO,Cp,CZ] z) [CQ,Gp,Ai,AO,Cp,DB] z)) [CQ,Gp,Ai,Bo,BJ,Cp,CZ] (n (n (n z [CQ,Gp,Ai,Bo,Cp,CZ] z) [Db,FM,Gg,GA,Ai,Cd,Cp] z) [Db,FM,Gp,GA,Ai,BJ,Cp] (n (n z [Dm,FM,Gg,GU,Ai,BJ,Cp] z) [Dm,FM,Gp,GA,Ai,BJ,Cp] z))) [Dx,FM,Gg,GA,Ai,BJ,CI] (n (n (n (n z [Dx,FM,Gg,GA,AA,BJ,Cp] z) [Dx,FX,Gg,GA,Ai,BJ,Cp] z) [DI,FM,Gg,GA,Ai,Cd,CI] (n (n z [DI,FM,Gg,GA,AA,Cd,Cp] z) [DI,FM,Gg,GU,Ai,BJ,CI] z)) [DI,FM,Gg,GU,AA,BJ,Cp] (n (n (n z [DI,FM,Gp,GA,Ai,BJ,CI] z) [DI,FM,Gp,GA,AA,BJ,Cp] z) [DI,FW,Gg,GA,Ai,BJ,Cp] (n z [DT,FM,Gg,GA,Ai,Cd,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbababa : t6bbababa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbababb := (n (n (n (n (n z [DT,FM,Gp,GA,Ai,BJ,CI] z) [DT,FM,Gp,GA,AA,BJ,Cp] z) [Ee,FM,Gg,GA,Ai,BJ,CI] (n (n z [Ee,FM,Gp,GA,Ai,BJ,CI] z) [Eq,FM,Gg,GA,Ai,BJ,CI] z)) [Eq,FM,Gg,GA,AA,BJ,Cp] (n (n (n z [EB,FM,Gg,GA,Ai,Cd,Cp] z) [EB,FM,Gg,GU,Ai,BJ,Cp] z) [EB,FM,Gp,GA,Ai,BJ,Cp] (n z [EM,FM,Gg,GA,Ai,Cd,CI] z))) [EM,FM,Gg,GU,AA,BJ,Cp] (n (n (n (n z [EM,FM,Gp,GA,Ai,BJ,CI] z) [EM,FM,Gp,GA,AA,BJ,Cp] z) [EX,FM,Gg,GA,AA,BJ,Cp] (n (n z [EX,FM,Gp,GA,AA,BJ,Cp] z) [Fi,FM,Gg,GA,Ai,BJ,CI] z)) [Fi,FM,Gg,GA,AA,BJ,Cp] (n (n (n z [Ft,FM,Gg,GA,Ai,Cd,Cp] z) [Ft,FM,Gg,GU,Ai,BJ,Cp] z) [Ft,FM,Gp,GA,Ai,BJ,Cp] (n z [FE,FM,Gg,GA,Ai,Cd,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbababb : t6bbababb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabab := (n t6bbababa [DT,FM,Gg,GU,AA,BJ,Cp] t6bbababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabab : t6bbabab.all (blocked 5 t5) = true := by
  simp only [t6bbabab, ReplayTree.all, n, ht6bbababa, ht6bbababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbaba := (n t6bbabaa [CQ,Gp,Ai,AO,BJ,Cp,CZ] t6bbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbaba : t6bbaba.all (blocked 5 t5) = true := by
  simp only [t6bbaba, ReplayTree.all, n, ht6bbabaa, ht6bbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabbaa := (n (n (n (n (n z [FE,FM,Gp,GA,Ai,BJ,CI] z) [FE,FM,Gp,GA,AA,BJ,Cp] z) [FE,Gb,Gg,GA,Ai,BJ,CI] (n (n z [FE,Gb,Gg,GA,AA,BJ,Cp] z) [FM,FT,Gg,GA,Ai,BJ,CI] z)) [FM,FT,Gg,GA,AA,BJ,Cp] (n (n (n z [FM,FV,Gg,GA,Ai,Cd,Cp] z) [FM,FV,Gg,GU,Ai,BJ,Cp] z) [FM,FV,Gp,GA,Ai,BJ,Cp] (n (n z [FM,FW,Gg,GA,Ai,BJ,CI] z) [FM,FW,Gg,GA,AA,BJ,Cp] z))) [FM,FX,Gg,GA,Ai,Cd,CI] (n (n (n (n z [FM,FX,Gg,GA,AA,Cd,Cp] z) [FM,FX,Gg,GU,Ai,BJ,CI] z) [FM,FX,Gg,GU,AA,BJ,Cp] (n (n z [FM,FX,Gp,GA,Ai,BJ,CI] z) [FM,FX,Gp,GA,AA,BJ,Cp] z)) [FM,Gb,Gg,Gv,Ai,BJ,CI] (n (n (n z [FM,Gb,Gg,Gv,AA,BJ,Cp] z) [FM,Gb,Gg,GA,Ai,BF,CI] z) [FM,Gb,Gg,GA,Ai,BJ,CH] (n z [FM,Gb,Gg,GA,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbaa : t6bbabbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabbab := (n (n (n (n (n z [FM,Gb,Gg,GA,Ai,CI,CZ] z) [FM,Gb,Gg,GA,Ai,CI,Dk] z) [FM,Gb,Gg,GA,Ai,CI,DB] (n (n z [FM,Gb,Gg,GA,Az,BJ,Cp] z) [FM,Gb,Gg,GA,AA,BF,Cp] z)) [FM,Gb,Gg,GA,AA,BJ,Cp] (n (n (n z [FM,Gb,Gg,GA,AA,BJ,CI] z) [FM,Gb,Gg,GA,AA,BJ,El] z) [FM,Gb,Gg,GA,AA,Cd,Cp] (n (n z [FM,Gb,Gg,GA,AA,Cp,CZ] z) [FM,Gb,Gg,GA,AA,Cp,Dk] z))) [FM,Gb,Gg,GA,AA,Cp,DB] (n (n (n (n z [FM,Gb,Gg,GA,AA,Cp,EF] z) [FM,Gb,Gg,GA,BJ,CI,EF] z) [FM,Gb,Gg,GA,Cp,CI,EF] (n (n z [FM,Gb,Gg,GU,Ai,BJ,CI] z) [FM,Gb,Gg,GU,AA,BJ,Cp] z)) [FM,Gb,Gg,Ai,AA,BJ,El] (n (n (n z [FM,Gb,Gg,Ai,AO,BJ,CI] z) [FM,Gb,Gg,Ai,AZ,BJ,CI] z) [FM,Gb,Gg,Ai,Bo,BJ,CI] (n z [FM,Gb,Gg,Ai,BJ,CI,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbab : t6bbabbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabba := (n t6bbabbaa [FM,Gb,Gg,GA,Ai,Cd,CI] t6bbabbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabba : t6bbabba.all (blocked 5 t5) = true := by
  simp only [t6bbabba, ReplayTree.all, n, ht6bbabbaa, ht6bbabbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabbba := (n (n (n (n (n z [FM,Gb,Gg,AA,AZ,BJ,Cp] z) [FM,Gb,Gg,AA,Bo,BJ,Cp] z) [FM,Gb,Gp,GA,Ai,BJ,CI] (n (n z [FM,Gb,Gp,GA,AA,BJ,Cp] z) [FM,Gg,Gk,GA,Ai,Cd,CI] z)) [FM,Gg,Gk,GU,AA,BJ,Cp] (n (n (n z [FM,Gg,Gm,GA,Ai,BJ,CI] z) [FM,Gg,Gm,GA,AA,BJ,Cp] z) [FM,Gg,Gp,Gv,Ai,BJ,CI] (n (n z [FM,Gg,Gp,Gv,AA,BJ,Cp] z) [FM,Gg,Gp,GA,Ai,BF,CI] z))) [FM,Gg,Gp,GA,Ai,BJ,CI] (n (n (n (n z [FM,Gg,Gp,GA,Ai,Cd,CI] z) [FM,Gg,Gp,GA,Ai,CI,CZ] z) [FM,Gg,Gp,GA,Ai,CI,DB] (n (n z [FM,Gg,Gp,GA,Ai,CI,DK] z) [FM,Gg,Gp,GA,AA,BF,Cp] z)) [FM,Gg,Gp,GA,AA,BJ,Cp] (n (n (n z [FM,Gg,Gp,GA,AA,BJ,CI] z) [FM,Gg,Gp,GA,AA,BJ,El] z) [FM,Gg,Gp,GA,AA,Cd,Cp] (n z [FM,Gg,Gp,GA,AA,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbba : t6bbabbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabbbb := (n (n (n (n (n z [FM,Gg,Gp,GA,AA,Cp,DK] z) [FM,Gg,Gp,GA,AA,Cp,EF] z) [FM,Gg,Gp,GA,BJ,CI,EF] (n (n z [FM,Gg,Gp,GA,Cp,CI,EF] z) [FM,Gg,Gp,GU,Ai,BJ,CI] z)) [FM,Gg,Gp,GU,AA,BJ,Cp] (n (n (n z [FM,Gg,Gp,Ai,AA,BJ,El] z) [FM,Gg,Gp,Ai,AO,BJ,CI] z) [FM,Gg,Gp,Ai,Bo,BJ,CI] (n z [FM,Gg,Gp,Ai,Bx,BJ,CI] z))) [FM,Gg,Gp,Ai,BJ,CI,El] (n (n (n (n z [FM,Gg,Gp,AA,AO,BJ,Cp] z) [FM,Gg,Gp,AA,Bo,BJ,Cp] z) [FM,Gg,Gp,AA,Bx,BJ,Cp] (n (n z [FM,Gg,Gr,GA,Ai,Ca,Cp] z) [FM,Gg,Gr,GA,Ai,Cd,CI] z)) [FM,Gg,Gr,GA,AA,Cd,Cp] (n (n (n z [FM,Gg,Gr,GM,Ai,BJ,Cp] z) [FM,Gg,Gr,GU,Ai,BJ,CI] z) [FM,Gg,Gr,GU,AA,BJ,Cp] (n z [FM,Gg,Gu,GA,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbbb : t6bbabbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbabbb := (n t6bbabbba [FM,Gg,Gp,GA,AA,Cp,DB] t6bbabbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabbb : t6bbabbb.all (blocked 5 t5) = true := by
  simp only [t6bbabbb, ReplayTree.all, n, ht6bbabbba, ht6bbabbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbabb := (n t6bbabba [FM,Gb,Gg,AA,AO,BJ,Cp] t6bbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbabb : t6bbabb.all (blocked 5 t5) = true := by
  simp only [t6bbabb, ReplayTree.all, n, ht6bbabba, ht6bbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbab := (n t6bbaba [FE,FM,Gg,GU,AA,BJ,Cp] t6bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbab : t6bbab.all (blocked 5 t5) = true := by
  simp only [t6bbab, ReplayTree.all, n, ht6bbaba, ht6bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bba := (n t6bbaa [CQ,Gg,Ai,AO,Cp,DK] t6bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bba : t6bba.all (blocked 5 t5) = true := by
  simp only [t6bba, ReplayTree.all, n, ht6bbaa, ht6bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbaaaa := (n (n (n (n (n z [FM,Gg,Gv,GA,Ai,Cd,CI] z) [FM,Gg,Gv,GP,Ai,BJ,CI] z) [FM,Gg,Gv,GP,AA,BJ,Cp] (n (n z [FM,Gg,Gv,GU,AA,BJ,Cp] z) [FM,Gg,Gv,GX,Ai,Cd,Cp] z)) [FM,Gg,Gv,Ai,BJ,Cd,CI] (n (n (n z [FM,Gg,Gv,Ai,Cd,Cp,CI] z) [FM,Gg,Gv,Ai,Cd,CI] z) [FM,Gg,GA,GI,AA,BJ,Cp] (n (n z [FM,Gg,GA,GM,AA,BJ,Cp] z) [FM,Gg,GA,GP,Ai,BJ,CI] z))) [FM,Gg,GA,GP,AA,BJ,Cp] (n (n (n (n z [FM,Gg,GA,GU,Ai,Cd,CI] z) [FM,Gg,GA,GU,AA,BF,Cp] z) [FM,Gg,GA,GU,AA,BJ,Cp] (n (n z [FM,Gg,GA,GU,AA,BJ,CI] z) [FM,Gg,GA,GU,AA,BJ,El] z)) [FM,Gg,GA,GU,AA,Cd,Cp] (n (n (n z [FM,Gg,GA,GU,AA,Cp,CZ] z) [FM,Gg,GA,GU,AA,Cp,DB] z) [FM,Gg,GA,GU,AA,Cp,EF] (n z [FM,Gg,GA,GX,Ai,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaaa : t6bbbaaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaaab := (n (n (n (n (n z [FM,Gg,GA,GZ,AA,Cd,Cp] z) [FM,Gg,GA,Ai,Ak,Cd,CI] z) [FM,Gg,GA,Ai,Au,Cd,CI] (n (n z [FM,Gg,GA,Ai,AA,BW,Cp] z) [FM,Gg,GA,Ai,AA,Cd,CI] z)) [FM,Gg,GA,Ai,AO,Cd,CI] (n (n (n z [FM,Gg,GA,Ai,Be,Cd,CI] z) [FM,Gg,GA,Ai,Bo,Cd,CI] z) [FM,Gg,GA,Ai,Bp,Cd,CI] (n (n z [FM,Gg,GA,Ai,BF,BW,CI] z) [FM,Gg,GA,Ai,BF,Cd,CI] z))) [FM,Gg,GA,Ai,BJ,BR,CI] (n (n (n (n z [FM,Gg,GA,Ai,BJ,BW,CI] z) [FM,Gg,GA,Ai,BJ,Ca,CI] z) [FM,Gg,GA,Ai,BJ,Cd,CI] (n (n z [FM,Gg,GA,Ai,BJ,CI,Dk] z) [FM,Gg,GA,Ai,BJ,CI,DK] z)) [FM,Gg,GA,Ai,BR,Cd,CI] (n (n (n z [FM,Gg,GA,Ai,BR,Cp,CI] z) [FM,Gg,GA,Ai,BR,CI] z) [FM,Gg,GA,Ai,BW,Cg,Cp] (n z [FM,Gg,GA,Ai,BW,Cp,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaab : t6bbbaaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaaa := (n t6bbbaaaa [FM,Gg,GA,GZ,Ai,Cd,CI] t6bbbaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaa : t6bbbaaa.all (blocked 5 t5) = true := by
  simp only [t6bbbaaa, ReplayTree.all, n, ht6bbbaaaa, ht6bbbaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbaaba := (n (n (n (n (n z [FM,Gg,GA,Ai,Ca,Cp,CI] z) [FM,Gg,GA,Ai,Ca,CI] z) [FM,Gg,GA,Ai,Cd,Cd,CI] (n (n z [FM,Gg,GA,Ai,Cd,Cg,Cp] z) [FM,Gg,GA,Ai,Cd,Cl,CI] z)) [FM,Gg,GA,Ai,Cd,Cn,CI] (n (n (n z [FM,Gg,GA,Ai,Cd,Cp,CI] z) [FM,Gg,GA,Ai,Cd,Cv,CI] z) [FM,Gg,GA,Ai,Cd,CA,CI] (n (n z [FM,Gg,GA,Ai,Cd,CD,CI] z) [FM,Gg,GA,Ai,Cd,CI] z))) [FM,Gg,GA,Ai,Cd,CI,CI] (n (n (n (n z [FM,Gg,GA,Ai,Cd,CI,CJ] z) [FM,Gg,GA,Ai,Cd,CI,CK] z) [FM,Gg,GA,Ai,Cd,CI,CL] (n (n z [FM,Gg,GA,Ai,Cd,CI,CZ] z) [FM,Gg,GA,Ai,Cd,CI,Dk] z)) [FM,Gg,GA,Ai,Cd,CI,Do] (n (n (n z [FM,Gg,GA,Ai,Cd,CI,Dt] z) [FM,Gg,GA,Ai,Cd,CI,Dz] z) [FM,Gg,GA,Ai,Cd,CI,DB] (n z [FM,Gg,GA,Ai,Cd,CI,DK] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaaba : t6bbbaaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaabb := (n (n (n (n (n z [FM,Gg,GA,Ai,Cd,CI,DU] z) [FM,Gg,GA,Ai,Cd,CI,Ed] z) [FM,Gg,GA,Ai,Cd,CI,El] (n (n z [FM,Gg,GA,Ai,Cd,CI,Ey] z) [FM,Gg,GA,Ai,Cd,CI,EF] z)) [FM,Gg,GA,Ai,Cd,CI,EO] (n (n (n z [FM,Gg,GA,Ai,Cd,CI,EW] z) [FM,Gg,GA,Ai,Cd,CI,Fe] z) [FM,Gg,GA,Ai,Cp,CI,Dk] (n (n z [FM,Gg,GA,Ai,Cp,CI,DK] z) [FM,Gg,GA,Ai,CI,CZ,Dk] z))) [FM,Gg,GA,Ai,CI,Dk] (n (n (n (n z [FM,Gg,GA,Ai,CI,DB,DK] z) [FM,Gg,GA,Ai,CI,DK] z) [FM,Gg,GA,AA,AZ,BJ,Cp] (n (n z [FM,Gg,GA,AA,Bx,BJ,Cp] z) [FM,Gg,GA,AA,BF,BW,Cp] z)) [FM,Gg,GA,AA,BJ,BW,Cp] (n (n (n z [FM,Gg,GA,AA,BJ,Cd,CI] z) [FM,Gg,GA,AA,BW,Cp] z) [FM,Gg,GA,AA,Cd,Cp,CA] (n z [FM,Gg,GA,AA,Cd,Cp,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaabb : t6bbbaabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaab := (n t6bbbaaba [FM,Gg,GA,Ai,Cd,CI,DM] t6bbbaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaab : t6bbbaab.all (blocked 5 t5) = true := by
  simp only [t6bbbaab, ReplayTree.all, n, ht6bbbaaba, ht6bbbaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbaa := (n t6bbbaaa [FM,Gg,GA,Ai,BW,CI] t6bbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaa : t6bbbaa.all (blocked 5 t5) = true := by
  simp only [t6bbbaa, ReplayTree.all, n, ht6bbbaaa, ht6bbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbabaa := (n (n (n (n (n z [FM,Gg,GA,BJ,Cd,CI,EF] z) [FM,Gg,GA,Cd,Cp,CI,EF] z) [FM,Gg,GA,Cd,CI,EF] (n (n z [FM,Gg,GI,GU,AA,BJ,Cp] z) [FM,Gg,GI,Ai,AA,BJ,Cp] z)) [FM,Gg,GI,AA,BJ,Cp] (n (n (n z [FM,Gg,GM,Ai,AA,BJ,Cp] z) [FM,Gg,GM,AA,BJ,Cp] z) [FM,Gg,GP,GX,Ai,BJ,Cp] (n (n z [FM,Gg,GP,Ai,AA,BJ,Cp] z) [FM,Gg,GP,Ai,BJ,Cp,CI] z))) [FM,Gg,GP,Ai,BJ,CI] (n (n (n (n z [FM,Gg,GP,AA,BJ,Cp] z) [FM,Gg,GU,GU,AA,BJ,Cp] z) [FM,Gg,GU,GX,Ai,BJ,Cp] (n (n z [FM,Gg,GU,GZ,AA,BJ,Cp] z) [FM,Gg,GU,Hc,AA,BJ,Cp] z)) [FM,Gg,GU,Ai,Au,BJ,CI] (n (n (n z [FM,Gg,GU,Ai,AA,BF,Cp] z) [FM,Gg,GU,Ai,AA,BJ,Cp] z) [FM,Gg,GU,Ai,AA,BJ,CI] (n z [FM,Gg,GU,Ai,AA,BJ,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabaa : t6bbbabaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbabab := (n (n (n (n (n z [FM,Gg,GU,Ai,AA,Cp,CZ] z) [FM,Gg,GU,Ai,AA,Cp,DB] z) [FM,Gg,GU,Ai,AA,Cp,EF] (n (n z [FM,Gg,GU,Ai,BF,Cg,Cp] z) [FM,Gg,GU,Ai,BJ,Cd,CI] z)) [FM,Gg,GU,Ai,BJ,Cg,Cp] (n (n (n z [FM,Gg,GU,Ai,BJ,Cl,CI] z) [FM,Gg,GU,Ai,Cd,Cp,CI] z) [FM,Gg,GU,Ai,Cd,CI] (n (n z [FM,Gg,GU,Ak,AA,BJ,Cp] z) [FM,Gg,GU,Au,AA,BJ,Cp] z))) [FM,Gg,GU,Av,AA,BJ,Cp] (n (n (n (n z [FM,Gg,GU,AA,AA,BJ,Cp] z) [FM,Gg,GU,AA,AB,BJ,Cp] z) [FM,Gg,GU,AA,AC,BJ,Cp] (n (n z [FM,Gg,GU,AA,AD,BJ,Cp] z) [FM,Gg,GU,AA,AO,BJ,Cp] z)) [FM,Gg,GU,AA,AZ,BJ,Cp] (n (n (n z [FM,Gg,GU,AA,Be,BJ,Cp] z) [FM,Gg,GU,AA,Bk,BJ,Cp] z) [FM,Gg,GU,AA,Bo,BJ,Cp] (n z [FM,Gg,GU,AA,Bp,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabab : t6bbbabab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbaba := (n t6bbbabaa [FM,Gg,GU,Ai,AA,Cd,Cp] t6bbbabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbaba : t6bbbaba.all (blocked 5 t5) = true := by
  simp only [t6bbbaba, ReplayTree.all, n, ht6bbbabaa, ht6bbbabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbabba := (n (n (n (n (n z [FM,Gg,GU,AA,BA,BJ,Cp] z) [FM,Gg,GU,AA,BF,BJ,Cp] z) [FM,Gg,GU,AA,BF,Cp] (n (n z [FM,Gg,GU,AA,BJ,Cd,Cp] z) [FM,Gg,GU,AA,BJ,Cl,Cp] z)) [FM,Gg,GU,AA,BJ,Cp] (n (n (n z [FM,Gg,GU,AA,BJ,Cp,Cv] z) [FM,Gg,GU,AA,BJ,Cp,CA] z) [FM,Gg,GU,AA,BJ,Cp,CI] (n (n z [FM,Gg,GU,AA,BJ,Cp,CZ] z) [FM,Gg,GU,AA,BJ,Cp,Do] z))) [FM,Gg,GU,AA,BJ,Cp,Dz] (n (n (n (n z [FM,Gg,GU,AA,BJ,Cp,DB] z) [FM,Gg,GU,AA,BJ,Cp,DU] z) [FM,Gg,GU,AA,BJ,Cp,Ed] (n (n z [FM,Gg,GU,AA,BJ,Cp,El] z) [FM,Gg,GU,AA,BJ,Cp,Ev] z)) [FM,Gg,GU,AA,BJ,Cp,EF] (n (n (n z [FM,Gg,GU,AA,BJ,Cp,ER] z) [FM,Gg,GU,AA,BJ,Cp,EW] z) [FM,Gg,GU,AA,BJ,Cp,Fe] (n z [FM,Gg,GU,AA,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabba : t6bbbabba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbabbb := (n (n (n (n (n z [FM,Gg,GU,AA,Cd,Cp] z) [FM,Gg,GU,AA,Cp,CZ] z) [FM,Gg,GU,AA,Cp,DB] (n (n z [FM,Gg,GU,AA,Cp,EF] z) [FM,Gg,Ai,AA,AZ,BJ,Cp] z)) [FM,Gg,Ai,AA,Bx,BJ,Cp] (n (n (n z [FM,Gg,Ai,AO,BJ,Cd,CI] z) [FM,Gg,Ai,AO,Cd,Cp,CI] z) [FM,Gg,Ai,AO,Cd,CI] (n z [FM,Gg,Ai,Bo,BJ,Cd,CI] z))) [FM,Gg,Ai,Bo,Cd,Cp,CI] (n (n (n (n z [FM,Gg,Ai,Bo,Cd,CI] z) [FM,Gg,Ai,BJ,Cd,CI,El] z) [FM,Gg,Ai,Cd,Cp,CI,El] (n (n z [FM,Gg,Ai,Cd,CI,El] z) [FM,Gg,AA,AO,AZ,BJ,Cp] z)) [FM,Gg,AA,AZ,BJ,Cp] (n (n (n z [FM,Gg,AA,Bo,Bx,BJ,Cp] z) [FM,Gg,AA,Bx,BJ,Cp] z) [FM,Gk,Gp,GA,Ai,BJ,CI] (n z [FM,Gk,Gp,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabbb : t6bbbabbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbabb := (n t6bbbabba [FM,Gg,GU,AA,BJ,El] t6bbbabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbabb : t6bbbabb.all (blocked 5 t5) = true := by
  simp only [t6bbbabb, ReplayTree.all, n, ht6bbbabba, ht6bbbabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbab := (n t6bbbaba [FM,Gg,GU,AA,Bx,BJ,Cp] t6bbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbab : t6bbbab.all (blocked 5 t5) = true := by
  simp only [t6bbbab, ReplayTree.all, n, ht6bbbaba, ht6bbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbba := (n t6bbbaa [FM,Gg,GA,AA,Cd,CI] t6bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbba : t6bbba.all (blocked 5 t5) = true := by
  simp only [t6bbba, ReplayTree.all, n, ht6bbbaa, ht6bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbaaa := (n (n (n (n (n z [FM,Gm,GA,Ai,BJ,Cp,CI] z) [FM,Gm,GA,Ai,BJ,CI] z) [FM,Gm,GA,AA,BJ,Cp] (n (n z [FM,Gp,Gp,GA,Ai,BJ,CI] z) [FM,Gp,Gp,GA,AA,BJ,Cp] z)) [FM,Gp,Gr,GA,Ai,BJ,CI] (n (n (n z [FM,Gp,Gr,GA,AA,BJ,Cp] z) [FM,Gp,Gt,GA,Ai,BJ,CI] z) [FM,Gp,Gt,GA,AA,BJ,Cp] (n (n z [FM,Gp,Gu,GA,Ai,BJ,CI] z) [FM,Gp,Gu,GA,AA,BJ,Cp] z))) [FM,Gp,Gv,GA,Ai,BJ,CI] (n (n (n (n z [FM,Gp,Gv,GA,AA,BJ,Cp] z) [FM,Gp,Gv,GX,Ai,BJ,Cp] z) [FM,Gp,Gv,Ai,AA,BJ,Cp] (n (n z [FM,Gp,Gv,Ai,BJ,Cp,CI] z) [FM,Gp,Gv,Ai,BJ,CI] z)) [FM,Gp,Gv,AA,BJ,Cp] (n (n (n z [FM,Gp,GA,GU,Ai,BJ,CI] z) [FM,Gp,GA,GU,AA,BJ,Cp] z) [FM,Gp,GA,GX,Ai,BJ,Cp] (n z [FM,Gp,GA,GZ,Ai,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaaa : t6bbbbaaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbaab := (n (n (n (n (n z [FM,Gp,GA,Ai,Ak,BJ,CI] z) [FM,Gp,GA,Ai,Au,BJ,CI] z) [FM,Gp,GA,Ai,AA,BF,Cp] (n (n z [FM,Gp,GA,Ai,AA,BJ,Cp] z) [FM,Gp,GA,Ai,AA,BJ,CI] z)) [FM,Gp,GA,Ai,AA,Cd,Cp] (n (n (n z [FM,Gp,GA,Ai,AA,Cp,CZ] z) [FM,Gp,GA,Ai,AA,Cp,DB] z) [FM,Gp,GA,Ai,AA,Cp,DK] (n (n z [FM,Gp,GA,Ai,AA,Cp,EF] z) [FM,Gp,GA,Ai,AO,BJ,CI] z))) [FM,Gp,GA,Ai,Be,BJ,CI] (n (n (n (n z [FM,Gp,GA,Ai,Bo,BJ,CI] z) [FM,Gp,GA,Ai,Bp,BJ,CI] z) [FM,Gp,GA,Ai,Bx,BJ,CI] (n (n z [FM,Gp,GA,Ai,By,BJ,CI] z) [FM,Gp,GA,Ai,BF,BJ,CI] z)) [FM,Gp,GA,Ai,BF,Cg,Cp] (n (n (n z [FM,Gp,GA,Ai,BF,Cp,CI] z) [FM,Gp,GA,Ai,BF,CI] z) [FM,Gp,GA,Ai,BJ,Cd,CI] (n z [FM,Gp,GA,Ai,BJ,Cg,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaab : t6bbbbaab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbaa := (n t6bbbbaaa [FM,Gp,GA,GZ,AA,BJ,Cp] t6bbbbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaa : t6bbbbaa.all (blocked 5 t5) = true := by
  simp only [t6bbbbaa, ReplayTree.all, n, ht6bbbbaaa, ht6bbbbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbaba := (n (n (n (n (n z [FM,Gp,GA,Ai,BJ,Cp,CI] z) [FM,Gp,GA,Ai,BJ,Cp,Fe] z) [FM,Gp,GA,Ai,BJ,Cv,CI] (n (n z [FM,Gp,GA,Ai,BJ,CA,CI] z) [FM,Gp,GA,Ai,BJ,CI] z)) [FM,Gp,GA,Ai,BJ,CI,CI] (n (n (n z [FM,Gp,GA,Ai,BJ,CI,CJ] z) [FM,Gp,GA,Ai,BJ,CI,CK] z) [FM,Gp,GA,Ai,BJ,CI,CZ] (n (n z [FM,Gp,GA,Ai,BJ,CI,Do] z) [FM,Gp,GA,Ai,BJ,CI,Dt] z))) [FM,Gp,GA,Ai,BJ,CI,Dz] (n (n (n (n z [FM,Gp,GA,Ai,BJ,CI,DB] z) [FM,Gp,GA,Ai,BJ,CI,DH] z) [FM,Gp,GA,Ai,BJ,CI,DK] (n (n z [FM,Gp,GA,Ai,BJ,CI,DM] z) [FM,Gp,GA,Ai,BJ,CI,DO] z)) [FM,Gp,GA,Ai,BJ,CI,DU] (n (n (n z [FM,Gp,GA,Ai,BJ,CI,El] z) [FM,Gp,GA,Ai,BJ,CI,Ey] z) [FM,Gp,GA,Ai,BJ,CI,EF] (n z [FM,Gp,GA,Ai,BJ,CI,EW] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbaba : t6bbbbaba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbabb := (n (n (n (n (n z [FM,Gp,GA,Ai,Cd,Cp,CI] z) [FM,Gp,GA,Ai,Cd,CI] z) [FM,Gp,GA,Ai,Cp,CI,CZ] (n (n z [FM,Gp,GA,Ai,Cp,CI,DB] z) [FM,Gp,GA,Ai,Cp,CI,DK] z)) [FM,Gp,GA,Ai,Cp,CI,EF] (n (n (n z [FM,Gp,GA,Ai,CI,CZ] z) [FM,Gp,GA,Ai,CI,DB] z) [FM,Gp,GA,Ai,CI,DK] (n z [FM,Gp,GA,Ak,AA,BJ,Cp] z))) [FM,Gp,GA,Au,AA,BJ,Cp] (n (n (n (n z [FM,Gp,GA,AA,AA,BJ,Cp] z) [FM,Gp,GA,AA,AB,BJ,Cp] z) [FM,Gp,GA,AA,AC,BJ,Cp] (n (n z [FM,Gp,GA,AA,AO,BJ,Cp] z) [FM,Gp,GA,AA,Be,BJ,Cp] z)) [FM,Gp,GA,AA,Bk,BJ,Cp] (n (n (n z [FM,Gp,GA,AA,Bo,BJ,Cp] z) [FM,Gp,GA,AA,Bp,BJ,Cp] z) [FM,Gp,GA,AA,Bx,BJ,Cp] (n z [FM,Gp,GA,AA,By,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbabb : t6bbbbabb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbab := (n t6bbbbaba [FM,Gp,GA,Ai,BJ,CI,Fe] t6bbbbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbab : t6bbbbab.all (blocked 5 t5) = true := by
  simp only [t6bbbbab, ReplayTree.all, n, ht6bbbbaba, ht6bbbbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbba := (n t6bbbbaa [FM,Gp,GA,Ai,BJ,Cl,CI] t6bbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbba : t6bbbba.all (blocked 5 t5) = true := by
  simp only [t6bbbba, ReplayTree.all, n, ht6bbbbaa, ht6bbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbbaa := (n (n (n (n (n z [FM,Gp,GA,AA,BD,BJ,Cp] z) [FM,Gp,GA,AA,BF,BJ,Cp] z) [FM,Gp,GA,AA,BF,Cp] (n (n z [FM,Gp,GA,AA,BJ,Cd,Cp] z) [FM,Gp,GA,AA,BJ,Cl,Cp] z)) [FM,Gp,GA,AA,BJ,Cp] (n (n (n z [FM,Gp,GA,AA,BJ,Cp,Cv] z) [FM,Gp,GA,AA,BJ,Cp,CA] z) [FM,Gp,GA,AA,BJ,Cp,CI] (n (n z [FM,Gp,GA,AA,BJ,Cp,CZ] z) [FM,Gp,GA,AA,BJ,Cp,Do] z))) [FM,Gp,GA,AA,BJ,Cp,Dz] (n (n (n (n z [FM,Gp,GA,AA,BJ,Cp,DB] z) [FM,Gp,GA,AA,BJ,Cp,DH] z) [FM,Gp,GA,AA,BJ,Cp,DK] (n (n z [FM,Gp,GA,AA,BJ,Cp,DU] z) [FM,Gp,GA,AA,BJ,Cp,El] z)) [FM,Gp,GA,AA,BJ,Cp,EF] (n (n (n z [FM,Gp,GA,AA,BJ,Cp,ER] z) [FM,Gp,GA,AA,BJ,Cp,EW] z) [FM,Gp,GA,AA,BJ,Cp,Fe] (n z [FM,Gp,GA,AA,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbaa : t6bbbbbaa.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbbab := (n (n (n (n (n z [FM,Gp,GA,AA,Cp,CZ] z) [FM,Gp,GA,AA,Cp,DB] z) [FM,Gp,GA,AA,Cp,DK] (n (n z [FM,Gp,GA,AA,Cp,EF] z) [FM,Gp,GU,Ai,AA,BJ,Cp] z)) [FM,Gp,GU,Ai,BJ,Cp,CI] (n (n (n z [FM,Gp,GU,Ai,BJ,CI] z) [FM,Gp,GU,AA,BJ,Cp] z) [FM,Gp,Ai,AA,AO,BJ,Cp] (n (n z [FM,Gp,Ai,AA,Bo,BJ,Cp] z) [FM,Gp,Ai,AA,Bx,BJ,Cp] z))) [FM,Gp,Ai,AA,BJ,Cp,El] (n (n (n (n z [FM,Gp,Ai,AO,BJ,Cp,CI] z) [FM,Gp,Ai,AO,BJ,CI] z) [FM,Gp,Ai,Bo,BJ,Cp,CI] (n (n z [FM,Gp,Ai,Bo,BJ,CI] z) [FM,Gp,Ai,Bx,BJ,Cp,CI] z)) [FM,Gp,Ai,Bx,BJ,CI] (n (n (n z [FM,Gp,Ai,BJ,Cp,CI,El] z) [FM,Gp,Ai,BJ,CI,El] z) [FM,Gp,AA,AO,BJ,Cp] (n z [FM,Gp,AA,Bo,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbab : t6bbbbbab.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbba := (n t6bbbbbaa [FM,Gp,GA,AA,Cd,Cp] t6bbbbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbba : t6bbbbba.all (blocked 5 t5) = true := by
  simp only [t6bbbbba, ReplayTree.all, n, ht6bbbbbaa, ht6bbbbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbbba := (n (n (n (n (n z [FV,Gb,Gg,GA,Ai,BJ,Cp] z) [FW,Gg,Gr,GA,Ai,BJ,Cp] z) [FW,Gg,GA,Ai,AA,BJ,Cp] (n (n z [FW,Gg,GA,Ai,BJ,Cp,CI] z) [FW,Gg,GA,Ai,BJ,CI] z)) [FW,Gg,GA,AA,BJ,Cp] (n (n (n z [FX,Gb,Gg,GA,Ai,BJ,CI] z) [FX,Gb,Gg,GA,AA,BJ,Cp] z) [Gb,Gg,GA,Ai,AA,Cp,CZ] (n (n z [Gb,Gg,GA,Ai,AO,BJ,CI] z) [Gb,Gg,GA,Ai,Be,BJ,CI] z))) [Gb,Gg,GA,Ai,BJ,CI,CZ] (n (n (n (n z [Gb,Gg,GA,Ai,BJ,CI,Do] z) [Gb,Gg,GA,Ai,BJ,CI,Dt] z) [Gb,Gg,GA,Ai,Cp,CI,CZ] (n (n z [Gb,Gg,GA,Ai,CI,CZ] z) [Gb,Gg,GA,AA,AO,BJ,Cp] z)) [Gb,Gg,GA,AA,Be,BJ,Cp] (n (n (n z [Gb,Gg,GA,AA,Bk,BJ,Cp] z) [Gb,Gg,GA,AA,BJ,Cp,CZ] z) [Gb,Gg,GA,AA,BJ,Cp,Do] (n z [Gb,Gg,GA,AA,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbba : t6bbbbbba.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbbbb := (n (n (n (n (n z [Gb,Gg,Ai,AO,BJ,Cp,CI] z) [Gb,Gg,Ai,AO,BJ,CI] z) [Gb,Gg,AA,AO,BJ,Cp] (n (n z [Gg,Gp,GA,Ai,BJ,CI,CZ] z) [Gg,Gp,GA,Ai,Cp,CI,CZ] z)) [Gg,Gp,GA,Ai,CI,CZ] (n (n (n z [Gg,Gp,GA,AA,AO,BJ,Cp] z) [Gg,Gp,Ai,AA,AO,BJ,Cp] z) [Gg,Gp,AA,AO,BJ,Cp] (n z [Gg,GA,GU,AA,AO,BJ,Cp] z))) [Gg,GA,Ai,BJ,Cd,CI,CZ] (n (n (n (n z [Gg,GA,Ai,BJ,CI,CZ,Dk] z) [Gg,GA,Ai,Cd,Cp,CI,CZ] z) [Gg,GA,Ai,Cd,CI,CZ] (n (n z [Gg,GA,Ai,Cp,CI,CZ,Dk] z) [Gg,GA,Ai,CI,CZ,Dk] z)) [Gg,GA,AA,AO,AZ,BJ,Cp] (n (n (n z [Gg,GU,Ai,AA,AO,BJ,Cp] z) [Gg,GU,AA,AO,BJ,Cp] z) [Gg,Ai,AA,AO,AZ,BJ,Cp] (n z [Gg,AA,AO,AZ,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbbb : t6bbbbbbb.all (blocked 5 t5) = true := by
  decide +kernel
def t6bbbbbb := (n t6bbbbbba [Gb,Gg,Ai,AA,AO,BJ,Cp] t6bbbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbbb : t6bbbbbb.all (blocked 5 t5) = true := by
  simp only [t6bbbbbb, ReplayTree.all, n, ht6bbbbbba, ht6bbbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbbb := (n t6bbbbba [FM,Gp,AA,Bx,BJ,Cp] t6bbbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbbb : t6bbbbb.all (blocked 5 t5) = true := by
  simp only [t6bbbbb, ReplayTree.all, n, ht6bbbbba, ht6bbbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbbb := (n t6bbbba [FM,Gp,GA,AA,BA,BJ,Cp] t6bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbbb : t6bbbb.all (blocked 5 t5) = true := by
  simp only [t6bbbb, ReplayTree.all, n, ht6bbbba, ht6bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bbb := (n t6bbba [FM,Gm,GA,Ai,AA,BJ,Cp] t6bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bbb : t6bbb.all (blocked 5 t5) = true := by
  simp only [t6bbb, ReplayTree.all, n, ht6bbba, ht6bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6bb := (n t6bba [FM,Gg,Gu,GA,AA,BJ,Cp] t6bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6bb : t6bb.all (blocked 5 t5) = true := by
  simp only [t6bb, ReplayTree.all, n, ht6bba, ht6bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6b := (n t6ba [CQ,Gg,Gv,Ai,Cd,Cp,CZ] t6bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6b : t6b.all (blocked 5 t5) = true := by
  simp only [t6b, ReplayTree.all, n, ht6ba, ht6bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t6 := (n t6a [CQ,FM,Gb,Gg,Ai,BJ,El] t6b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht6 : t6.all (blocked 5 t5) = true := by
  simp only [t6, ReplayTree.all, n, ht6a, ht6b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s6 : sound 6 t6 := layer_sound s5 ht6
def t7aaaaa := (n (n (n (n (n z [Aa,BB,CQ,FM,Gg,GA,Cp,EF] z) [Aa,BB,CQ,FM,Gg,Ai,BJ,El] (n z [Aa,BB,CQ,Gg,GA,Ai,Cp,CZ] z)) [Aa,BB,CQ,Gg,Ai,AO,BJ,Cp] (n (n z [Aa,BB,FM,Gg,GA,Ai,BJ,CI] z) [Aa,BB,FM,Gg,GA,AA,BJ,Cp] (n z [Aa,CQ,FM,Gg,GA,Ai,Cd,Cp] z))) [Aa,CQ,FM,Gg,GU,Ai,BJ,Cp] (n (n (n z [Aa,CQ,FM,Gp,GA,Ai,BJ,Cp] z) [Ab,BB,CQ,FM,Gg,GA,Cp,EF] (n z [Ab,BB,CQ,FM,Gg,Ai,BJ,El] z)) [Ab,BB,CQ,Gg,GA,Ai,Cp,CZ] (n (n z [Ab,BB,CQ,Gg,Ai,AO,BJ,Cp] z) [Ab,BB,FM,Gg,GA,Ai,BJ,CI] (n z [Ab,BB,FM,Gg,GA,AA,BJ,Cp] z)))) [Ab,CQ,FM,Gg,GA,Ai,Cd,Cp] (n (n (n (n z [Ab,CQ,FM,Gg,GU,Ai,BJ,Cp] z) [Ab,CQ,FM,Gp,GA,Ai,BJ,Cp] (n z [Ci,BB,CQ,FM,Gg,GA,Cp,EF] z)) [Ci,BB,CQ,FM,Gg,Ai,BJ,El] (n (n z [Ci,BB,CQ,Gg,GA,Ai,Cp,CZ] z) [Ci,BB,CQ,Gg,Ai,AO,BJ,Cp] (n z [Ci,BB,FM,Gg,GA,Ai,BJ,CI] z))) [Ci,BB,FM,Gg,GA,AA,BJ,Cp] (n (n (n z [Ci,CQ,FM,Gg,GA,Ai,Cd,Cp] z) [Ci,CQ,FM,Gg,GU,Ai,BJ,Cp] (n z [Ci,CQ,FM,Gp,GA,Ai,BJ,Cp] z)) [Ep,BB,CQ,FM,Gg,GA,Cp,EF] (n (n z [Ep,BB,CQ,FM,Gg,Ai,BJ,El] z) [Ep,BB,CQ,Gg,GA,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaaa : t7aaaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaaab := (n (n (n (n (n z [Ep,BB,FM,Gg,GA,Ai,BJ,CI] z) [Ep,BB,FM,Gg,GA,AA,BJ,Cp] (n z [Ep,CQ,FM,Gg,GA,Ai,Cd,Cp] z)) [Ep,CQ,FM,Gg,GU,Ai,BJ,Cp] (n (n z [Ep,CQ,FM,Gp,GA,Ai,BJ,Cp] z) [FO,BB,CQ,FM,Gg,GA,Cp,EF] (n z [FO,BB,CQ,FM,Gg,Ai,BJ,El] z))) [FO,BB,CQ,Gg,GA,Ai,Cp,CZ] (n (n (n z [FO,BB,CQ,Gg,Ai,AO,BJ,Cp] z) [FO,BB,FM,Gg,GA,Ai,BJ,CI] (n z [FO,BB,FM,Gg,GA,AA,BJ,Cp] z)) [FO,CQ,FM,Gg,GA,Ai,Cd,Cp] (n (n z [FO,CQ,FM,Gg,GU,Ai,BJ,Cp] z) [FO,CQ,FM,Gp,GA,Ai,BJ,Cp] (n z [Ga,BB,CQ,FM,Gg,GA,Cp,EF] z)))) [Ga,BB,CQ,FM,Gg,Ai,BJ,El] (n (n (n (n z [Ga,BB,CQ,Gg,GA,Ai,Cp,CZ] z) [Ga,BB,CQ,Gg,Ai,AO,BJ,Cp] (n z [Ga,BB,FM,Gg,GA,Ai,BJ,CI] z)) [Ga,BB,FM,Gg,GA,AA,BJ,Cp] (n (n z [Ga,CQ,FM,Gg,GA,Ai,Cd,Cp] z) [Ga,CQ,FM,Gg,GU,Ai,BJ,Cp] (n z [Ga,CQ,FM,Gp,GA,Ai,BJ,Cp] z))) [Gl,BB,CQ,FM,Gg,GA,Cp,EF] (n (n (n z [Gl,BB,CQ,FM,Gg,Ai,BJ,El] z) [Gl,BB,CQ,Gg,GA,Ai,Cp,CZ] (n z [Gl,BB,CQ,Gg,Ai,AO,BJ,Cp] z)) [Gl,BB,FM,Gg,GA,Ai,BJ,CI] (n (n z [Gl,BB,FM,Gg,GA,AA,BJ,Cp] z) [Gl,CQ,FM,Gg,GA,Ai,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaab : t7aaaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaaa := (n t7aaaaa [Ep,BB,CQ,Gg,Ai,AO,BJ,Cp] t7aaaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaa : t7aaaa.all (blocked 6 t6) = true := by
  simp only [t7aaaa, ReplayTree.all, n, ht7aaaaa, ht7aaaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aaaba := (n (n (n (n (n z [Gl,CQ,FM,Gp,GA,Ai,BJ,Cp] z) [Gw,BB,CQ,FM,Gg,GA,Cp,EF] (n z [Gw,BB,CQ,FM,Gg,Ai,BJ,El] z)) [Gw,BB,CQ,Gg,GA,Ai,Cp,CZ] (n (n z [Gw,BB,CQ,Gg,Ai,AO,BJ,Cp] z) [Gw,BB,FM,Gg,GA,Ai,BJ,CI] (n z [Gw,BB,FM,Gg,GA,AA,BJ,Cp] z))) [Gw,CQ,FM,Gg,GA,Ai,Cd,Cp] (n (n (n z [Gw,CQ,FM,Gg,GU,Ai,BJ,Cp] z) [Gw,CQ,FM,Gp,GA,Ai,BJ,Cp] (n z [GH,BB,CQ,FM,Gg,GA,Cp,EF] z)) [GH,BB,CQ,FM,Gg,Ai,BJ,El] (n (n z [GH,BB,CQ,Gg,GA,Ai,Cp,CZ] z) [GH,BB,CQ,Gg,Ai,AO,BJ,Cp] (n z [GH,BB,FM,Gg,GA,Ai,BJ,CI] z)))) [GH,BB,FM,Gg,GA,AA,BJ,Cp] (n (n (n (n z [GH,CQ,FM,Gg,GA,Ai,Cd,Cp] z) [GH,CQ,FM,Gg,GU,Ai,BJ,Cp] (n z [GH,CQ,FM,Gp,GA,Ai,BJ,Cp] z)) [Ac,BB,CQ,FM,Gg,GA,Cp,EF] (n (n z [Ac,BB,CQ,FM,Gg,Ai,BJ,El] z) [Ac,BB,CQ,Gg,GA,Ai,Cp,CZ] (n z [Ac,BB,CQ,Gg,Ai,AO,BJ,Cp] z))) [Ac,BB,FM,Gg,GA,Ai,BJ,CI] (n (n (n z [Ac,BB,FM,Gg,GA,AA,BJ,Cp] z) [Ac,CQ,FM,Gg,GA,Ai,Cd,Cp] (n z [Ac,CQ,FM,Gg,GU,Ai,BJ,Cp] z)) [Ac,CQ,FM,Gp,GA,Ai,BJ,Cp] (n (n z [Ay,AJ,FM,Gg,GA,Ai,BJ,Cp] z) [Ay,BB,CQ,FM,Gg,GA,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaaba : t7aaaba.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaabb := (n (n (n (n (n z [Ay,BB,CQ,Gg,GA,Ai,Cp,CZ] z) [Ay,BB,CQ,Gg,Ai,AO,BJ,Cp] (n z [Ay,BB,FM,Gg,GA,Ai,BJ,CI] z)) [Ay,BB,FM,Gg,GA,AA,BJ,Cp] (n (n z [Ay,BB,FX,Gg,GA,Ai,BJ,Cp] z) [Ay,CQ,FM,Gg,GA,Ai,Cd,Cp] (n z [Ay,CQ,FM,Gg,GU,Ai,BJ,Cp] z))) [Ay,CQ,FM,Gp,GA,Ai,BJ,Cp] (n (n (n z [AJ,BB,CQ,FM,Gg,GA,Cp,EF] z) [AJ,BB,CQ,FM,Gg,Ai,BJ,El] (n z [AJ,BB,CQ,Gg,GA,Ai,Cp,CZ] z)) [AJ,BB,CQ,Gg,Ai,AO,BJ,Cp] (n (n z [AJ,BB,FM,Gg,GA,Ai,BJ,CI] z) [AJ,BB,FM,Gg,GA,AA,BJ,Cp] (n z [AJ,CQ,FM,Gg,Gv,Ai,BJ,Cp] z)))) [AJ,CQ,FM,Gg,GA,Ai,BF,Cp] (n (n (n (n z [AJ,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [AJ,CQ,FM,Gg,GA,Ai,BJ,Cy] (n z [AJ,CQ,FM,Gg,GA,Ai,BJ,CI] z)) [AJ,CQ,FM,Gg,GA,Ai,BJ,El] (n (n z [AJ,CQ,FM,Gg,GA,Ai,Ca,Cp] z) [AJ,CQ,FM,Gg,GA,Ai,Cd,Cp] (n z [AJ,CQ,FM,Gg,GA,Ai,Cp,CZ] z))) [AJ,CQ,FM,Gg,GA,Ai,Cp,DB] (n (n (n z [AJ,CQ,FM,Gg,GA,Ai,Cp,EF] z) [AJ,CQ,FM,Gg,GA,Ar,BJ,Cp] (n z [AJ,CQ,FM,Gg,GA,AA,BJ,Cp] z)) [AJ,CQ,FM,Gg,GA,BJ,Cp,EF] (n (n z [AJ,CQ,FM,Gg,GA,Cp,EF] z) [AJ,CQ,FM,Gg,GM,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaabb : t7aaabb.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaab := (n t7aaaba [Ay,BB,CQ,FM,Gg,Ai,BJ,El] t7aaabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaab : t7aaab.all (blocked 6 t6) = true := by
  simp only [t7aaab, ReplayTree.all, n, ht7aaaba, ht7aaabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aaa := (n t7aaaa [Gl,CQ,FM,Gg,GU,Ai,BJ,Cp] t7aaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaa : t7aaa.all (blocked 6 t6) = true := by
  simp only [t7aaa, ReplayTree.all, n, ht7aaaa, ht7aaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aabaa := (n (n (n (n (n z [AJ,CQ,FM,Gg,Ai,AO,BJ,Cp] z) [AJ,CQ,FM,Gg,Ai,Bo,BJ,Cp] (n z [AJ,CQ,FM,Gg,Ai,BJ,Cp,El] z)) [AJ,CQ,FM,Gg,Ai,BJ,El] (n (n z [AJ,CQ,FM,Gm,GA,Ai,BJ,Cp] z) [AJ,CQ,FM,Gp,GA,Ai,BJ,Cp] (n z [AJ,CQ,FW,Gg,GA,Ai,BJ,Cp] z))) [AJ,CQ,Gg,GA,Ai,AO,BJ,Cp] (n (n (n z [AJ,CQ,Gg,GA,Ai,BJ,Cp,CZ] z) [AJ,CQ,Gg,GA,Ai,Cp,CZ] (n z [AJ,CQ,Gg,Ai,AO,BJ,Cp] z)) [AJ,DI,FM,Gg,GA,Ai,BJ,Cp] (n (n z [AJ,FM,Gg,Gr,GA,Ai,BJ,Cp] z) [AJ,FM,Gg,GA,Ai,AA,BJ,Cp] (n z [AJ,FM,Gg,GA,Ai,BJ,Cp,CI] z)))) [AJ,FM,Gg,GA,Ai,BJ,CI] (n (n (n (n z [AJ,FM,Gg,GA,AA,BJ,Cp] z) [AU,CQ,FM,Gg,GA,Ai,BJ,Cp] (n z [Bf,CQ,FM,Gg,GA,Ai,BJ,Cp] z)) [Bq,CQ,FM,Gg,GA,Ai,BJ,Cp] (n (n z [BB,CF,FM,Gg,GA,Ai,BJ,Cp] z) [BB,CQ,DI,FM,Gg,GA,Cp,EF] (n z [BB,CQ,DI,FM,Gg,Ai,BJ,El] z))) [BB,CQ,DI,Gg,GA,Ai,Cp,CZ] (n (n (n z [BB,CQ,DI,Gg,Ai,AO,BJ,Cp] z) [BB,CQ,DT,FM,Gg,GA,Ai,BF] (n z [BB,CQ,DT,FM,Gg,GA,Cp,EF] z)) [BB,CQ,DT,FM,Gg,Ai,BJ,El] (n (n z [BB,CQ,DT,FM,GA,Ai,BJ,Dz] z) [BB,CQ,DT,Gg,GA,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabaa : t7aabaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7aabab := (n (n (n (n (n z [BB,CQ,EM,FM,Gg,Gv,BJ,Cp] z) [BB,CQ,EM,FM,Gg,GA,Cp,EF] (n z [BB,CQ,EM,FM,Gg,Ai,BJ,El] z)) [BB,CQ,EM,FM,GA,Bp,BJ,Cp] (n (n z [BB,CQ,EM,Gg,GA,Ai,Cp,CZ] z) [BB,CQ,EM,Gg,Ai,AO,BJ,Cp] (n z [BB,CQ,FE,FM,Gg,GA,Cp,EF] z))) [BB,CQ,FE,FM,Gg,Ai,BJ,El] (n (n (n z [BB,CQ,FE,Gg,GA,Ai,Cp,CZ] z) [BB,CQ,FE,Gg,Ai,AO,BJ,Cp] (n z [BB,CQ,FE,Gk,GA,Ai,BJ,Cp] z)) [BB,CQ,FL,Gg,GA,Ai,BJ,Cp] (n (n z [BB,CQ,FM,FX,Gg,GA,Cp,EF] z) [BB,CQ,FM,FX,Gg,Ai,BJ,El] (n z [BB,CQ,FM,Gb,Gg,GA,Cp,EF] z)))) [BB,CQ,FM,Gb,Gg,Ai,BJ,El] (n (n (n (n z [BB,CQ,FM,Gg,Gk,GA,Cp,EF] z) [BB,CQ,FM,Gg,Gk,Ai,BJ,El] (n z [BB,CQ,FM,Gg,Gp,GA,Cp,EF] z)) [BB,CQ,FM,Gg,Gp,Ai,BJ,El] (n (n z [BB,CQ,FM,Gg,Gr,GA,Cp,EF] z) [BB,CQ,FM,Gg,Gr,Ai,BJ,El] (n z [BB,CQ,FM,Gg,Gv,GA,Cp,EF] z))) [BB,CQ,FM,Gg,Gv,Ai,BF,Cp] (n (n (n z [BB,CQ,FM,Gg,Gv,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,Gv,Ai,BJ,CI] (n z [BB,CQ,FM,Gg,Gv,Ai,BJ,Eh] z)) [BB,CQ,FM,Gg,Gv,Ai,BJ,El] (n (n z [BB,CQ,FM,Gg,Gv,Ai,Cd,Cp] z) [BB,CQ,FM,Gg,Gv,Ai,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabab : t7aabab.all (blocked 6 t6) = true := by
  decide +kernel
def t7aaba := (n t7aabaa [BB,CQ,DT,Gg,Ai,AO,BJ,Cp] t7aabab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aaba : t7aaba.all (blocked 6 t6) = true := by
  simp only [t7aaba, ReplayTree.all, n, ht7aabaa, ht7aabab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aabba := (n (n (n (n (n z [BB,CQ,FM,Gg,Gv,Ai,Cp,DS] z) [BB,CQ,FM,Gg,Gv,Ai,Cp,EF] (n z [BB,CQ,FM,Gg,Gv,Ak,BJ,Cp] z)) [BB,CQ,FM,Gg,Gv,AA,BJ,Cp] (n (n z [BB,CQ,FM,Gg,Gv,Be,BJ,Cp] z) [BB,CQ,FM,Gg,Gv,BJ,Cp,EF] (n z [BB,CQ,FM,Gg,Gv,BJ,Cp,EW] z))) [BB,CQ,FM,Gg,Gv,Cp,EF] (n (n (n z [BB,CQ,FM,Gg,Gx,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,Gy,Ai,BJ,Cp] (n z [BB,CQ,FM,Gg,Gz,Ai,BJ,Cp] z)) [BB,CQ,FM,Gg,GA,GU,Cp,EF] (n (n z [BB,CQ,FM,Gg,GA,GZ,Cp,EF] z) [BB,CQ,FM,Gg,GA,Ag,BJ,Cp] (n z [BB,CQ,FM,Gg,GA,Ai,BF,Cp] z)))) [BB,CQ,FM,Gg,GA,Ai,BF,Cv] (n (n (n (n z [BB,CQ,FM,Gg,GA,Ai,BF,CI] z) [BB,CQ,FM,Gg,GA,Ai,BF,Do] (n z [BB,CQ,FM,Gg,GA,Ai,BF,El] z)) [BB,CQ,FM,Gg,GA,Ai,BF,EW] (n (n z [BB,CQ,FM,Gg,GA,Ai,BG,Cp] z) [BB,CQ,FM,Gg,GA,Ai,BH,Cp] (n z [BB,CQ,FM,Gg,GA,Ai,BI,Cp] z))) [BB,CQ,FM,Gg,GA,Ai,BJ,Co] (n (n (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cq] (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cr] z)) [BB,CQ,FM,Gg,GA,Ai,BJ,Cs] (n (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cw] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cy] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabba : t7aabba.all (blocked 6 t6) = true := by
  decide +kernel
def t7aabbb := (n (n (n (n (n z [BB,CQ,FM,Gg,GA,Ai,BJ,CP] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Dl] (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Eh] z)) [BB,CQ,FM,Gg,GA,Ai,BJ,El] (n (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Ey] z) [BB,CQ,FM,Gg,GA,Ai,BK,Cp] (n z [BB,CQ,FM,Gg,GA,Ai,BL,Cp] z))) [BB,CQ,FM,Gg,GA,Ai,BN,Cp] (n (n (n z [BB,CQ,FM,Gg,GA,Ai,BO,Cp] z) [BB,CQ,FM,Gg,GA,Ai,BQ,Cp] (n z [BB,CQ,FM,Gg,GA,Ai,BW,Cp] z)) [BB,CQ,FM,Gg,GA,Ai,Ca,Cp] (n (n z [BB,CQ,FM,Gg,GA,Ai,Cd,Cp] z) [BB,CQ,FM,Gg,GA,Ai,Cd,CI] (n z [BB,CQ,FM,Gg,GA,Ai,Co] z)))) [BB,CQ,FM,Gg,GA,Ai,Co,Cp] (n (n (n (n z [BB,CQ,FM,Gg,GA,Ai,Co,DB] z) [BB,CQ,FM,Gg,GA,Ai,Cp,Ct] (n z [BB,CQ,FM,Gg,GA,Ai,Cp,CM] z)) [BB,CQ,FM,Gg,GA,Ai,Cp,CT] (n (n z [BB,CQ,FM,Gg,GA,Ai,Cp,CV] z) [BB,CQ,FM,Gg,GA,Ai,Cp,CZ] (n z [BB,CQ,FM,Gg,GA,Ai,Cp,Dk] z))) [BB,CQ,FM,Gg,GA,Ai,Cp,Dy] (n (n (n z [BB,CQ,FM,Gg,GA,Ai,Cp,DB] z) [BB,CQ,FM,Gg,GA,Ai,Cp,DD] (n z [BB,CQ,FM,Gg,GA,Ai,Cp,DK] z)) [BB,CQ,FM,Gg,GA,Ai,Cp,DS] (n (n z [BB,CQ,FM,Gg,GA,Ai,Cp,EA] z) [BB,CQ,FM,Gg,GA,Ai,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabbb : t7aabbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7aabb := (n t7aabba [BB,CQ,FM,Gg,GA,Ai,BJ,CI] t7aabbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aabb : t7aabb.all (blocked 6 t6) = true := by
  simp only [t7aabb, ReplayTree.all, n, ht7aabba, ht7aabbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aab := (n t7aaba [BB,CQ,FM,Gg,Gv,Ai,Cp,DB] t7aabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aab : t7aab.all (blocked 6 t6) = true := by
  simp only [t7aab, ReplayTree.all, n, ht7aaba, ht7aabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aa := (n t7aaa [AJ,CQ,FM,Gg,GU,Ai,BJ,Cp] t7aab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aa : t7aa.all (blocked 6 t6) = true := by
  simp only [t7aa, ReplayTree.all, n, ht7aaa, ht7aab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abaaa := (n (n (n (n (n z [BB,CQ,FM,Gg,GA,Ai,Cp,Fw] z) [BB,CQ,FM,Gg,GA,Ai,Cp,FB] (n z [BB,CQ,FM,Gg,GA,Ai,CI,CZ] z)) [BB,CQ,FM,Gg,GA,Ai,CI,DB] (n (n z [BB,CQ,FM,Gg,GA,Ai,DB,El] z) [BB,CQ,FM,Gg,GA,Ai,El,EF] (n z [BB,CQ,FM,Gg,GA,Aj,BJ,Cp] z))) [BB,CQ,FM,Gg,GA,Ak,Cp,EF] (n (n (n z [BB,CQ,FM,Gg,GA,Al,BJ,Cp] z) [BB,CQ,FM,Gg,GA,Am,BJ,Cp] (n z [BB,CQ,FM,Gg,GA,Ao,BJ,Cp] z)) [BB,CQ,FM,Gg,GA,Ar,BJ,Cp] (n (n z [BB,CQ,FM,Gg,GA,Au,Cp,EF] z) [BB,CQ,FM,Gg,GA,AA,BF,Cp] (n z [BB,CQ,FM,Gg,GA,AA,BJ,Cp] z)))) [BB,CQ,FM,Gg,GA,AA,BJ,CI] (n (n (n (n z [BB,CQ,FM,Gg,GA,AA,BJ,El] z) [BB,CQ,FM,Gg,GA,AA,Cd,Cp] (n z [BB,CQ,FM,Gg,GA,AA,Cp,CZ] z)) [BB,CQ,FM,Gg,GA,AA,Cp,DB] (n (n z [BB,CQ,FM,Gg,GA,AA,Cp,EF] z) [BB,CQ,FM,Gg,GA,AE,BJ,Cp] (n z [BB,CQ,FM,Gg,GA,AO,Cp,EF] z))) [BB,CQ,FM,Gg,GA,Bb,BJ,Cp] (n (n (n z [BB,CQ,FM,Gg,GA,Be,Cp,EF] z) [BB,CQ,FM,Gg,GA,Bo,Cp,EF] (n z [BB,CQ,FM,Gg,GA,Bp,Cp,EF] z)) [BB,CQ,FM,Gg,GA,BF,Cp,EA] (n (n z [BB,CQ,FM,Gg,GA,BF,Cp,EF] z) [BB,CQ,FM,Gg,GA,BJ,Cp,EA] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abaaa : t7abaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7abaab := (n (n (n (n (n z [BB,CQ,FM,Gg,GA,BJ,Cp,ER] z) [BB,CQ,FM,Gg,GA,BJ,CI,EF] (n z [BB,CQ,FM,Gg,GA,BJ,El,EF] z)) [BB,CQ,FM,Gg,GA,Cd,Cp,EF] (n (n z [BB,CQ,FM,Gg,GA,Cl,Cp,EF] z) [BB,CQ,FM,Gg,GA,Cp,Cv,EF] (n z [BB,CQ,FM,Gg,GA,Cp,CA,EF] z))) [BB,CQ,FM,Gg,GA,Cp,CI,EF] (n (n (n z [BB,CQ,FM,Gg,GA,Cp,CZ,EF] z) [BB,CQ,FM,Gg,GA,Cp,Do,EF] (n z [BB,CQ,FM,Gg,GA,Cp,Dz,EF] z)) [BB,CQ,FM,Gg,GA,Cp,DB,EF] (n (n z [BB,CQ,FM,Gg,GA,Cp,DU,EF] z) [BB,CQ,FM,Gg,GA,Cp,El,EF] (n z [BB,CQ,FM,Gg,GA,Cp,EA] z)))) [BB,CQ,FM,Gg,GA,Cp,EF] (n (n (n (n z [BB,CQ,FM,Gg,GA,Cp,EF,EF] z) [BB,CQ,FM,Gg,GA,Cp,EF,EG] (n z [BB,CQ,FM,Gg,GA,Cp,EF,EO] z)) [BB,CQ,FM,Gg,GA,Cp,EF,ER] (n (n z [BB,CQ,FM,Gg,GA,Cp,EF,EW] z) [BB,CQ,FM,Gg,GA,Cp,EF,Fa] (n z [BB,CQ,FM,Gg,GA,Cp,EF,Fw] z))) [BB,CQ,FM,Gg,GA,Cp,EF,FB] (n (n (n z [BB,CQ,FM,Gg,GA,El,EF] z) [BB,CQ,FM,Gg,GB,Ai,BJ,Cp] (n z [BB,CQ,FM,Gg,GC,Ai,BJ,Cp] z)) [BB,CQ,FM,Gg,GD,Ai,BJ,Cp] (n (n z [BB,CQ,FM,Gg,GE,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,GG,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abaab : t7abaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7abaa := (n t7abaaa [BB,CQ,FM,Gg,GA,BJ,Cp,EF] t7abaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abaa : t7abaa.all (blocked 6 t6) = true := by
  simp only [t7abaa, ReplayTree.all, n, ht7abaaa, ht7abaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7ababa := (n (n (n (n (n z [BB,CQ,FM,Gg,GP,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,GU,Ai,BF,Cp] (n z [BB,CQ,FM,Gg,GU,Ai,BJ,Cp] z)) [BB,CQ,FM,Gg,GU,Ai,BJ,CI] (n (n z [BB,CQ,FM,Gg,GU,Ai,BJ,El] z) [BB,CQ,FM,Gg,GU,Ai,Cd,Cp] (n z [BB,CQ,FM,Gg,GU,Ai,Cp,CZ] z))) [BB,CQ,FM,Gg,GU,Ai,Cp,DB] (n (n (n z [BB,CQ,FM,Gg,GU,Ai,Cp,EF] z) [BB,CQ,FM,Gg,GU,AA,BJ,Cp] (n z [BB,CQ,FM,Gg,GZ,Ai,BJ,El] z)) [BB,CQ,FM,Gg,Ad,Ai,BJ,Cp] (n (n z [BB,CQ,FM,Gg,Ag,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,Ag,Bo,BJ,Cp] (n z [BB,CQ,FM,Gg,Ag,BJ,Cp] z)))) [BB,CQ,FM,Gg,Ah,Ai,BJ,Cp] (n (n (n (n z [BB,CQ,FM,Gg,Ai,Ak,BJ,El] z) [BB,CQ,FM,Gg,Ai,Au,BJ,El] (n z [BB,CQ,FM,Gg,Ai,AA,BJ,El] z)) [BB,CQ,FM,Gg,Ai,AH,BJ,Cp] (n (n z [BB,CQ,FM,Gg,Ai,AL,BJ,Cp] z) [BB,CQ,FM,Gg,Ai,AO,BF,Cp] (n z [BB,CQ,FM,Gg,Ai,AO,BJ,Cp] z))) [BB,CQ,FM,Gg,Ai,AO,BJ,CI] (n (n (n z [BB,CQ,FM,Gg,Ai,AO,BJ,El] z) [BB,CQ,FM,Gg,Ai,AO,Cd,Cp] (n z [BB,CQ,FM,Gg,Ai,AO,Cp,CZ] z)) [BB,CQ,FM,Gg,Ai,AO,Cp,DB] (n (n z [BB,CQ,FM,Gg,Ai,AO,Cp,EF] z) [BB,CQ,FM,Gg,Ai,AZ,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ababa : t7ababa.all (blocked 6 t6) = true := by
  decide +kernel
def t7ababb := (n (n (n (n (n z [BB,CQ,FM,Gg,Ai,Bm,BJ,Cp] z) [BB,CQ,FM,Gg,Ai,Bo,BF,Cp] (n z [BB,CQ,FM,Gg,Ai,Bo,BJ,Cp] z)) [BB,CQ,FM,Gg,Ai,Bo,BJ,CI] (n (n z [BB,CQ,FM,Gg,Ai,Bo,BJ,El] z) [BB,CQ,FM,Gg,Ai,Bo,Cd,Cp] (n z [BB,CQ,FM,Gg,Ai,Bo,Cp,CZ] z))) [BB,CQ,FM,Gg,Ai,Bo,Cp,DB] (n (n (n z [BB,CQ,FM,Gg,Ai,Bo,Cp,EF] z) [BB,CQ,FM,Gg,Ai,Bp,BJ,El] (n z [BB,CQ,FM,Gg,Ai,Bs,BJ,Cp] z)) [BB,CQ,FM,Gg,Ai,Bx,BJ,Cp] (n (n z [BB,CQ,FM,Gg,Ai,BF,BJ,El] z) [BB,CQ,FM,Gg,Ai,BF,Cp,DR] (n z [BB,CQ,FM,Gg,Ai,BF,Cp,El] z)))) [BB,CQ,FM,Gg,Ai,BF,El] (n (n (n (n z [BB,CQ,FM,Gg,Ai,BJ,Cd,El] z) [BB,CQ,FM,Gg,Ai,BJ,Cl,El] (n z [BB,CQ,FM,Gg,Ai,BJ,Cp,DR] z)) [BB,CQ,FM,Gg,Ai,BJ,Cp,Eh] (n (n z [BB,CQ,FM,Gg,Ai,BJ,Cp,El] z) [BB,CQ,FM,Gg,Ai,BJ,Cp,Ev] (n z [BB,CQ,FM,Gg,Ai,BJ,Cp,Fs] z))) [BB,CQ,FM,Gg,Ai,BJ,Cp,Fz] (n (n (n z [BB,CQ,FM,Gg,Ai,BJ,Cv,El] z) [BB,CQ,FM,Gg,Ai,BJ,CA,El] (n z [BB,CQ,FM,Gg,Ai,BJ,CI,El] z)) [BB,CQ,FM,Gg,Ai,BJ,CZ,El] (n (n z [BB,CQ,FM,Gg,Ai,BJ,Do,El] z) [BB,CQ,FM,Gg,Ai,BJ,Dz,El] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ababb : t7ababb.all (blocked 6 t6) = true := by
  decide +kernel
def t7abab := (n t7ababa [BB,CQ,FM,Gg,Ai,Be,BJ,El] t7ababb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abab : t7abab.all (blocked 6 t6) = true := by
  simp only [t7abab, ReplayTree.all, n, ht7ababa, ht7ababb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7aba := (n t7abaa [BB,CQ,FM,Gg,GM,Ai,BJ,Cp] t7abab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7aba : t7aba.all (blocked 6 t6) = true := by
  simp only [t7aba, ReplayTree.all, n, ht7abaa, ht7abab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abbaa := (n (n (n (n (n z [BB,CQ,FM,Gg,Ai,BJ,DU,El] z) [BB,CQ,FM,Gg,Ai,BJ,Eh] (n z [BB,CQ,FM,Gg,Ai,BJ,El] z)) [BB,CQ,FM,Gg,Ai,BJ,El,El] (n (n z [BB,CQ,FM,Gg,Ai,BJ,El,Em] z) [BB,CQ,FM,Gg,Ai,BJ,El,Ev] (n z [BB,CQ,FM,Gg,Ai,BJ,El,Ey] z))) [BB,CQ,FM,Gg,Ai,BJ,El,EF] (n (n (n z [BB,CQ,FM,Gg,Ai,BJ,El,EW] z) [BB,CQ,FM,Gg,Ai,BJ,El,EY] (n z [BB,CQ,FM,Gg,Ai,BJ,El,Fs] z)) [BB,CQ,FM,Gg,Ai,BJ,El,Fz] (n (n z [BB,CQ,FM,Gg,Ai,Cd,Cp,El] z) [BB,CQ,FM,Gg,Ai,Cp,CZ,El] (n z [BB,CQ,FM,Gg,Ai,Cp,DB,El] z)))) [BB,CQ,FM,Gg,Ai,Cp,El,EF] (n (n (n (n z [BB,CQ,FM,Gg,Ai,DB,El] z) [BB,CQ,FM,Gg,Ai,El,EF] (n z [BB,CQ,FM,Gg,AA,AO,BJ,Cp] z)) [BB,CQ,FM,Gg,AA,Bo,BJ,Cp] (n (n z [BB,CQ,FM,Gg,Bo,BJ,Cp,EF] z) [BB,CQ,FM,Gg,Bo,Cp,EF] (n z [BB,CQ,FM,Gg,BJ,Cp,El,EF] z))) [BB,CQ,FM,Gg,BJ,El,EF] (n (n (n z [BB,CQ,FM,Gg,Cp,El,EF] z) [BB,CQ,FM,Gg,El,EF] (n z [BB,CQ,FM,Gh,GA,Ai,BJ,Cp] z)) [BB,CQ,FM,Gi,GA,Ai,BJ,Cp] (n (n z [BB,CQ,FM,Gj,GA,Ai,BJ,Cp] z) [BB,CQ,FM,Gm,GA,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbaa : t7abbaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7abbab := (n (n (n (n (n z [BB,CQ,FM,Gp,GA,Ai,BF,Cp] z) [BB,CQ,FM,Gp,GA,Ai,BJ,Cp] (n z [BB,CQ,FM,Gp,GA,Ai,BJ,CI] z)) [BB,CQ,FM,Gp,GA,Ai,Cd,Cp] (n (n z [BB,CQ,FM,Gp,GA,Ai,Cp,CZ] z) [BB,CQ,FM,Gp,GA,Ai,Cp,DB] (n z [BB,CQ,FM,Gp,GA,Ai,Cp,DK] z))) [BB,CQ,FM,Gp,GA,Ai,Cp,EF] (n (n (n z [BB,CQ,FM,Gp,GA,AA,BJ,Cp] z) [BB,CQ,FM,Gp,GU,Ai,BJ,Cp] (n z [BB,CQ,FM,Gp,Ai,AO,BJ,Cp] z)) [BB,CQ,FM,Gp,Ai,Bo,BJ,Cp] (n (n z [BB,CQ,FM,Gp,Ai,Bx,BJ,Cp] z) [BB,CQ,FM,Gp,Ai,BJ,Cp,El] (n z [BB,CQ,FM,Gr,GA,Ai,Cp,DB] z)))) [BB,CQ,FM,Gr,Ai,Bo,BJ,Cp] (n (n (n (n z [BB,CQ,FM,Gv,Ai,Bm,BJ,Cp] z) [BB,CQ,FM,GA,Ai,Bm,BJ,Cp] (n z [BB,CQ,FM,GA,Ai,Bo,Cp,DB] z)) [BB,CQ,FM,GA,Ai,BF,Cp,Dy] (n (n z [BB,CQ,FM,GA,Ai,BJ,Cp,Dy] z) [BB,CQ,FM,GA,Ai,Cp,Dy] (n z [BB,CQ,FM,GA,Ai,Cp,Dz,DB] z))) [BB,CQ,FM,Ai,Bm,BJ,Cp] (n (n (n z [BB,CQ,FM,Ai,Bo,Bp,BJ,Cp] z) [BB,CQ,FM,Ai,Bo,BJ,Cp,DB] (n z [BB,CQ,FM,Ai,Bo,Cp,DB] z)) [BB,CQ,FN,Gg,GA,Ai,BJ,Cp] (n (n z [BB,CQ,FP,Gg,GA,Ai,BJ,Cp] z) [BB,CQ,FQ,Gg,GA,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbab : t7abbab.all (blocked 6 t6) = true := by
  decide +kernel
def t7abba := (n t7abbaa [BB,CQ,FM,Gp,Gv,Ai,BJ,Cp] t7abbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abba : t7abba.all (blocked 6 t6) = true := by
  simp only [t7abba, ReplayTree.all, n, ht7abbaa, ht7abbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abbba := (n (n (n (n (n z [BB,CQ,FW,Gg,GA,Ai,BJ,Cp] z) [BB,CQ,FX,Gg,GA,Ai,Cp,CZ] (n z [BB,CQ,FX,Gg,Ai,AO,BJ,Cp] z)) [BB,CQ,Gb,Gg,GA,Ai,Cp,CZ] (n (n z [BB,CQ,Gb,Gg,Ai,AO,BJ,Cp] z) [BB,CQ,Gc,Gg,GA,Ai,BJ,Cp] (n z [BB,CQ,Ge,Gg,GA,Ai,BJ,Cp] z))) [BB,CQ,Gg,Gk,GA,Ai,Cp,CZ] (n (n (n z [BB,CQ,Gg,Gk,Ai,AO,BJ,Cp] z) [BB,CQ,Gg,Gp,GA,Ai,Cp,CZ] (n z [BB,CQ,Gg,Gp,Ai,AO,BJ,Cp] z)) [BB,CQ,Gg,Gr,GA,Ai,Cp,CZ] (n (n z [BB,CQ,Gg,Gr,Ai,AO,BJ,Cp] z) [BB,CQ,Gg,Gv,GA,Ai,Cp,CZ] (n z [BB,CQ,Gg,Gv,Ai,AL,BJ,Cp] z)))) [BB,CQ,Gg,Gv,Ai,AO,BJ,Cp] (n (n (n (n z [BB,CQ,Gg,Gv,Ai,BJ,Cp,CZ] z) [BB,CQ,Gg,Gv,Ai,Cp,CZ] (n z [BB,CQ,Gg,GA,GU,Ai,Cp,CZ] z)) [BB,CQ,Gg,GA,GZ,Ai,Cp,CZ] (n (n z [BB,CQ,Gg,GA,Ai,Ak,Cp,CZ] z) [BB,CQ,Gg,GA,Ai,Au,Cp,CZ] (n z [BB,CQ,Gg,GA,Ai,AA,Cp,CZ] z))) [BB,CQ,Gg,GA,Ai,AL,BJ,Cp] (n (n (n z [BB,CQ,Gg,GA,Ai,AO,BF,Cp] z) [BB,CQ,Gg,GA,Ai,AO,BJ,Cp] (n z [BB,CQ,Gg,GA,Ai,AO,BJ,CI] z)) [BB,CQ,Gg,GA,Ai,AO,BJ,El] (n (n z [BB,CQ,Gg,GA,Ai,AO,Cd,Cp] z) [BB,CQ,Gg,GA,Ai,AO,Cp,CZ] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbba : t7abbba.all (blocked 6 t6) = true := by
  decide +kernel
def t7abbbb := (n (n (n (n (n z [BB,CQ,Gg,GA,Ai,AO,Cp,EF] z) [BB,CQ,Gg,GA,Ai,Be,Cp,CZ] (n z [BB,CQ,Gg,GA,Ai,Bo,Cp,CZ] z)) [BB,CQ,Gg,GA,Ai,Bp,Cp,CZ] (n (n z [BB,CQ,Gg,GA,Ai,BF,Cp,CV] z) [BB,CQ,Gg,GA,Ai,BF,Cp,CZ] (n z [BB,CQ,Gg,GA,Ai,BJ,Cp,CV] z))) [BB,CQ,Gg,GA,Ai,BJ,Cp,CZ] (n (n (n z [BB,CQ,Gg,GA,Ai,BJ,Cp,Fj] z) [BB,CQ,Gg,GA,Ai,BJ,CI,CZ] (n z [BB,CQ,Gg,GA,Ai,BJ,CZ,El] z)) [BB,CQ,Gg,GA,Ai,Cd,Cp,CZ] (n (n z [BB,CQ,Gg,GA,Ai,Cl,Cp,CZ] z) [BB,CQ,Gg,GA,Ai,Cp,Cv,CZ] (n z [BB,CQ,Gg,GA,Ai,Cp,CA,CZ] z)))) [BB,CQ,Gg,GA,Ai,Cp,CI,CZ] (n (n (n (n z [BB,CQ,Gg,GA,Ai,Cp,CV] z) [BB,CQ,Gg,GA,Ai,Cp,CZ] (n z [BB,CQ,Gg,GA,Ai,Cp,CZ,CZ] z)) [BB,CQ,Gg,GA,Ai,Cp,CZ,Di] (n (n z [BB,CQ,Gg,GA,Ai,Cp,CZ,Dk] z) [BB,CQ,Gg,GA,Ai,Cp,CZ,Do] (n z [BB,CQ,Gg,GA,Ai,Cp,CZ,Dq] z))) [BB,CQ,Gg,GA,Ai,Cp,CZ,Dz] (n (n (n z [BB,CQ,Gg,GA,Ai,Cp,CZ,DB] z) [BB,CQ,Gg,GA,Ai,Cp,CZ,DD] (n z [BB,CQ,Gg,GA,Ai,Cp,CZ,DU] z)) [BB,CQ,Gg,GA,Ai,Cp,CZ,El] (n (n z [BB,CQ,Gg,GA,Ai,Cp,CZ,EF] z) [BB,CQ,Gg,GA,Ai,Cp,CZ,EW] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbbb : t7abbbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7abbb := (n t7abbba [BB,CQ,Gg,GA,Ai,AO,Cp,DB] t7abbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abbb : t7abbb.all (blocked 6 t6) = true := by
  simp only [t7abbb, ReplayTree.all, n, ht7abbba, ht7abbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7abb := (n t7abba [BB,CQ,FR,Gg,GA,Ai,BJ,Cp] t7abbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7abb : t7abb.all (blocked 6 t6) = true := by
  simp only [t7abb, ReplayTree.all, n, ht7abba, ht7abbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7ab := (n t7aba [BB,CQ,FM,Gg,Ai,BJ,DB,El] t7abb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ab : t7ab.all (blocked 6 t6) = true := by
  simp only [t7ab, ReplayTree.all, n, ht7aba, ht7abb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7a := (n t7aa [BB,CQ,FM,Gg,GA,Ai,Cp,EO] t7ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7a : t7a.all (blocked 6 t6) = true := by
  simp only [t7a, ReplayTree.all, n, ht7aa, ht7ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7baaaa := (n (n (n (n (n z [BB,CQ,Gg,GA,Ai,Cp,CZ,Fw] z) [BB,CQ,Gg,GA,Ai,CI,CZ] (n z [BB,CQ,Gg,GA,AA,AO,BJ,Cp] z)) [BB,CQ,Gg,GA,AA,BJ,Cp,CZ] (n (n z [BB,CQ,Gg,GA,AA,Cp,CZ] z) [BB,CQ,Gg,GA,AO,BJ,Cp,EF] (n z [BB,CQ,Gg,GA,AO,Cp,EF] z))) [BB,CQ,Gg,GA,BJ,Cp,CZ,EF] (n (n (n z [BB,CQ,Gg,GA,Cp,CZ,EF] z) [BB,CQ,Gg,GU,Ai,AO,BJ,Cp] (n z [BB,CQ,Gg,GU,Ai,BJ,Cp,CZ] z)) [BB,CQ,Gg,GU,Ai,Cp,CZ] (n (n z [BB,CQ,Gg,GZ,Ai,AO,BJ,Cp] z) [BB,CQ,Gg,Ai,Ak,AO,BJ,Cp] (n z [BB,CQ,Gg,Ai,Au,AO,BJ,Cp] z)))) [BB,CQ,Gg,Ai,AA,AO,BJ,Cp] (n (n (n (n z [BB,CQ,Gg,Ai,AL,BJ,Cp] z) [BB,CQ,Gg,Ai,AO,AO,BJ,Cp] (n z [BB,CQ,Gg,Ai,AO,AV,BJ,Cp] z)) [BB,CQ,Gg,Ai,AO,AZ,BJ,Cp] (n (n z [BB,CQ,Gg,Ai,AO,Be,BJ,Cp] z) [BB,CQ,Gg,Ai,AO,Bg,BJ,Cp] (n z [BB,CQ,Gg,Ai,AO,Bo,BJ,Cp] z))) [BB,CQ,Gg,Ai,AO,Bp,BJ,Cp] (n (n (n z [BB,CQ,Gg,Ai,AO,Bs,BJ,Cp] z) [BB,CQ,Gg,Ai,AO,BF,BJ,Cp] (n z [BB,CQ,Gg,Ai,AO,BF,Cp] z)) [BB,CQ,Gg,Ai,AO,BJ,Cd,Cp] (n (n z [BB,CQ,Gg,Ai,AO,BJ,Cl,Cp] z) [BB,CQ,Gg,Ai,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaaa : t7baaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7baaab := (n (n (n (n (n z [BB,CQ,Gg,Ai,AO,BJ,Cp,CA] z) [BB,CQ,Gg,Ai,AO,BJ,Cp,CI] (n z [BB,CQ,Gg,Ai,AO,BJ,Cp,CZ] z)) [BB,CQ,Gg,Ai,AO,BJ,Cp,Do] (n (n z [BB,CQ,Gg,Ai,AO,BJ,Cp,Dz] z) [BB,CQ,Gg,Ai,AO,BJ,Cp,DB] (n z [BB,CQ,Gg,Ai,AO,BJ,Cp,DU] z))) [BB,CQ,Gg,Ai,AO,BJ,Cp,El] (n (n (n z [BB,CQ,Gg,Ai,AO,BJ,Cp,EF] z) [BB,CQ,Gg,Ai,AO,BJ,Cp,EW] (n z [BB,CQ,Gg,Ai,AO,BJ,Cp,Fj] z)) [BB,CQ,Gg,Ai,AO,BJ,Cp,Fs] (n (n z [BB,CQ,Gg,Ai,AO,BJ,CI] z) [BB,CQ,Gg,Ai,AO,BJ,El] (n z [BB,CQ,Gg,Ai,AO,Cd,Cp] z)))) [BB,CQ,Gg,Ai,AO,Cp,CZ] (n (n (n (n z [BB,CQ,Gg,Ai,AO,Cp,DB] z) [BB,CQ,Gg,Ai,AO,Cp,EF] (n z [BB,CQ,Gg,Ai,Bo,BJ,Cp,CZ] z)) [BB,CQ,Gg,Ai,Bo,Cp,CZ] (n (n z [BB,CQ,Gg,Ai,BJ,Cp,CZ,El] z) [BB,CQ,Gg,Ai,BJ,CZ,El] (n z [BB,CQ,Gg,Ai,Cp,CZ,El] z))) [BB,CQ,Gg,AA,AO,BJ,Cp] (n (n (n z [BB,Db,FM,Gg,GA,Ai,BJ,Cp] z) [BB,Dm,FM,Gg,GA,Ai,BJ,Cp] (n z [BB,DI,FM,Gg,GA,Ai,BJ,CI] z)) [BB,DI,FM,Gg,GA,AA,BJ,Cp] (n (n z [BB,DT,FM,Gg,GA,Ai,BJ,CI] z) [BB,DT,FM,Gg,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaab : t7baaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7baaa := (n t7baaaa [BB,CQ,Gg,Ai,AO,BJ,Cp,Cv] t7baaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaa : t7baaa.all (blocked 6 t6) = true := by
  simp only [t7baaa, ReplayTree.all, n, ht7baaaa, ht7baaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7baaba := (n (n (n (n (n z [BB,EM,FM,Gg,GA,Ai,BJ,CI] z) [BB,EM,FM,Gg,GA,AA,BJ,Cp] (n z [BB,Ft,FM,Gg,GA,Ai,BJ,Cp] z)) [BB,FE,FM,Gg,GA,Ai,BJ,CI] (n (n z [BB,FE,FM,Gg,GA,AA,BJ,Cp] z) [BB,FM,FV,Gg,GA,Ai,BJ,Cp] (n z [BB,FM,FX,Gg,GA,Ai,BJ,CI] z))) [BB,FM,FX,Gg,GA,AA,BJ,Cp] (n (n (n z [BB,FM,Gb,Gg,GA,Ai,BJ,CI] z) [BB,FM,Gb,Gg,GA,AA,BJ,Cp] (n z [BB,FM,Gg,Gk,GA,Ai,BJ,CI] z)) [BB,FM,Gg,Gk,GA,AA,BJ,Cp] (n (n z [BB,FM,Gg,Gp,GA,Ai,BJ,CI] z) [BB,FM,Gg,Gp,GA,AA,BJ,Cp] (n z [BB,FM,Gg,Gr,GA,Ai,BJ,CI] z)))) [BB,FM,Gg,Gr,GA,AA,BJ,Cp] (n (n (n (n z [BB,FM,Gg,Gv,GA,Ai,BJ,CI] z) [BB,FM,Gg,Gv,GA,AA,BJ,Cp] (n z [BB,FM,Gg,Gv,GX,Ai,BJ,Cp] z)) [BB,FM,Gg,Gv,Ai,AA,BJ,Cp] (n (n z [BB,FM,Gg,Gv,Ai,BJ,Cp,CI] z) [BB,FM,Gg,Gv,Ai,BJ,CI] (n z [BB,FM,Gg,Gv,AA,BJ,Cp] z))) [BB,FM,Gg,GA,GU,Ai,BJ,CI] (n (n (n z [BB,FM,Gg,GA,GU,AA,BJ,Cp] z) [BB,FM,Gg,GA,GX,Ai,BJ,Cp] (n z [BB,FM,Gg,GA,GZ,Ai,BJ,CI] z)) [BB,FM,Gg,GA,GZ,AA,BJ,Cp] (n (n z [BB,FM,Gg,GA,Ai,Ak,BJ,CI] z) [BB,FM,Gg,GA,Ai,Au,BJ,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baaba : t7baaba.all (blocked 6 t6) = true := by
  decide +kernel
def t7baabb := (n (n (n (n (n z [BB,FM,Gg,GA,Ai,AA,BJ,Cp] z) [BB,FM,Gg,GA,Ai,AA,BJ,CI] (n z [BB,FM,Gg,GA,Ai,AA,BJ,El] z)) [BB,FM,Gg,GA,Ai,AA,Cd,Cp] (n (n z [BB,FM,Gg,GA,Ai,AA,Cp,CZ] z) [BB,FM,Gg,GA,Ai,AA,Cp,DB] (n z [BB,FM,Gg,GA,Ai,AA,Cp,EF] z))) [BB,FM,Gg,GA,Ai,AO,BJ,CI] (n (n (n z [BB,FM,Gg,GA,Ai,Be,BJ,CI] z) [BB,FM,Gg,GA,Ai,Bo,BJ,CI] (n z [BB,FM,Gg,GA,Ai,Bp,BJ,CI] z)) [BB,FM,Gg,GA,Ai,BF,BJ,CI] (n (n z [BB,FM,Gg,GA,Ai,BF,Cg,Cp] z) [BB,FM,Gg,GA,Ai,BF,Cp,CI] (n z [BB,FM,Gg,GA,Ai,BF,CI] z)))) [BB,FM,Gg,GA,Ai,BJ,Cd,CI] (n (n (n (n z [BB,FM,Gg,GA,Ai,BJ,Cg,Cp] z) [BB,FM,Gg,GA,Ai,BJ,Cl,CI] (n z [BB,FM,Gg,GA,Ai,BJ,Cp,CI] z)) [BB,FM,Gg,GA,Ai,BJ,Cp,Fe] (n (n z [BB,FM,Gg,GA,Ai,BJ,Cv,CI] z) [BB,FM,Gg,GA,Ai,BJ,CA,CI] (n z [BB,FM,Gg,GA,Ai,BJ,CI] z))) [BB,FM,Gg,GA,Ai,BJ,CI,CI] (n (n (n z [BB,FM,Gg,GA,Ai,BJ,CI,CJ] z) [BB,FM,Gg,GA,Ai,BJ,CI,CK] (n z [BB,FM,Gg,GA,Ai,BJ,CI,CZ] z)) [BB,FM,Gg,GA,Ai,BJ,CI,Do] (n (n z [BB,FM,Gg,GA,Ai,BJ,CI,Dt] z) [BB,FM,Gg,GA,Ai,BJ,CI,Dz] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baabb : t7baabb.all (blocked 6 t6) = true := by
  decide +kernel
def t7baab := (n t7baaba [BB,FM,Gg,GA,Ai,AA,BF,Cp] t7baabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baab : t7baab.all (blocked 6 t6) = true := by
  simp only [t7baab, ReplayTree.all, n, ht7baaba, ht7baabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7baa := (n t7baaa [BB,EB,FM,Gg,GA,Ai,BJ,Cp] t7baab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baa : t7baa.all (blocked 6 t6) = true := by
  simp only [t7baa, ReplayTree.all, n, ht7baaa, ht7baab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7babaa := (n (n (n (n (n z [BB,FM,Gg,GA,Ai,BJ,CI,DM] z) [BB,FM,Gg,GA,Ai,BJ,CI,DU] (n z [BB,FM,Gg,GA,Ai,BJ,CI,El] z)) [BB,FM,Gg,GA,Ai,BJ,CI,Ey] (n (n z [BB,FM,Gg,GA,Ai,BJ,CI,EF] z) [BB,FM,Gg,GA,Ai,BJ,CI,EW] (n z [BB,FM,Gg,GA,Ai,BJ,CI,Fe] z))) [BB,FM,Gg,GA,Ai,Cd,Cp,CI] (n (n (n z [BB,FM,Gg,GA,Ai,Cd,CI] z) [BB,FM,Gg,GA,Ai,Cp,CI,CZ] (n z [BB,FM,Gg,GA,Ai,Cp,CI,DB] z)) [BB,FM,Gg,GA,Ai,Cp,CI,EF] (n (n z [BB,FM,Gg,GA,Ai,CI,CZ] z) [BB,FM,Gg,GA,Ai,CI,DB] (n z [BB,FM,Gg,GA,Ak,AA,BJ,Cp] z)))) [BB,FM,Gg,GA,Au,AA,BJ,Cp] (n (n (n (n z [BB,FM,Gg,GA,AA,AA,BJ,Cp] z) [BB,FM,Gg,GA,AA,AB,BJ,Cp] (n z [BB,FM,Gg,GA,AA,AC,BJ,Cp] z)) [BB,FM,Gg,GA,AA,AO,BJ,Cp] (n (n z [BB,FM,Gg,GA,AA,Be,BJ,Cp] z) [BB,FM,Gg,GA,AA,Bk,BJ,Cp] (n z [BB,FM,Gg,GA,AA,Bo,BJ,Cp] z))) [BB,FM,Gg,GA,AA,Bp,BJ,Cp] (n (n (n z [BB,FM,Gg,GA,AA,BA,BJ,Cp] z) [BB,FM,Gg,GA,AA,BF,BJ,Cp] (n z [BB,FM,Gg,GA,AA,BF,Cp] z)) [BB,FM,Gg,GA,AA,BJ,Cd,Cp] (n (n z [BB,FM,Gg,GA,AA,BJ,Cl,Cp] z) [BB,FM,Gg,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babaa : t7babaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7babab := (n (n (n (n (n z [BB,FM,Gg,GA,AA,BJ,Cp,CA] z) [BB,FM,Gg,GA,AA,BJ,Cp,CI] (n z [BB,FM,Gg,GA,AA,BJ,Cp,CZ] z)) [BB,FM,Gg,GA,AA,BJ,Cp,Do] (n (n z [BB,FM,Gg,GA,AA,BJ,Cp,Dz] z) [BB,FM,Gg,GA,AA,BJ,Cp,DB] (n z [BB,FM,Gg,GA,AA,BJ,Cp,DU] z))) [BB,FM,Gg,GA,AA,BJ,Cp,El] (n (n (n z [BB,FM,Gg,GA,AA,BJ,Cp,EF] z) [BB,FM,Gg,GA,AA,BJ,Cp,ER] (n z [BB,FM,Gg,GA,AA,BJ,Cp,EW] z)) [BB,FM,Gg,GA,AA,BJ,Cp,Fe] (n (n z [BB,FM,Gg,GA,AA,BJ,CI] z) [BB,FM,Gg,GA,AA,BJ,El] (n z [BB,FM,Gg,GA,AA,Cd,Cp] z)))) [BB,FM,Gg,GA,AA,Cp,CZ] (n (n (n (n z [BB,FM,Gg,GA,AA,Cp,DB] z) [BB,FM,Gg,GA,AA,Cp,EF] (n z [BB,FM,Gg,GA,BJ,Cp,CI,EF] z)) [BB,FM,Gg,GA,BJ,CI,EF] (n (n z [BB,FM,Gg,GA,Cp,CI,EF] z) [BB,FM,Gg,GU,Ai,AA,BJ,Cp] (n z [BB,FM,Gg,GU,Ai,BJ,Cp,CI] z))) [BB,FM,Gg,GU,Ai,BJ,CI] (n (n (n z [BB,FM,Gg,GU,AA,BJ,Cp] z) [BB,FM,Gg,Ai,AA,AO,BJ,Cp] (n z [BB,FM,Gg,Ai,AA,Bo,BJ,Cp] z)) [BB,FM,Gg,Ai,AA,BJ,Cp,El] (n (n z [BB,FM,Gg,Ai,AA,BJ,El] z) [BB,FM,Gg,Ai,AO,BJ,Cp,CI] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babab : t7babab.all (blocked 6 t6) = true := by
  decide +kernel
def t7baba := (n t7babaa [BB,FM,Gg,GA,AA,BJ,Cp,Cv] t7babab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7baba : t7baba.all (blocked 6 t6) = true := by
  simp only [t7baba, ReplayTree.all, n, ht7babaa, ht7babab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7babba := (n (n (n (n (n z [BB,FM,Gg,Ai,Bo,BJ,Cp,CI] z) [BB,FM,Gg,Ai,Bo,BJ,CI] (n z [BB,FM,Gg,Ai,BJ,Cp,CI,El] z)) [BB,FM,Gg,Ai,BJ,CI,El] (n (n z [BB,FM,Gg,AA,AO,BJ,Cp] z) [BB,FM,Gg,AA,Bo,BJ,Cp] (n z [BB,FM,Gp,GA,Ai,AA,BJ,Cp] z))) [BB,FM,Gp,GA,Ai,BJ,Cp,CI] (n (n (n z [BB,FM,Gp,GA,Ai,BJ,CI] z) [BB,FM,Gp,GA,AA,BJ,Cp] (n z [BB,Gg,GA,Ai,AA,AO,BJ,Cp] z)) [BB,Gg,GA,Ai,BJ,Cp,CI,CZ] (n (n z [BB,Gg,GA,Ai,BJ,CI,CZ] z) [BB,Gg,GA,Ai,Cp,CI,CZ] (n z [BB,Gg,GA,Ai,CI,CZ] z)))) [BB,Gg,GA,AA,AO,BJ,Cp] (n (n (n (n z [BB,Gg,Ai,AA,AO,BJ,Cp] z) [BB,Gg,AA,AO,BJ,Cp] (n z [BM,CQ,FM,Gg,GA,Ai,BJ,Cp] z)) [BX,CQ,FM,Gg,GA,Ai,BJ,Cp] (n (n z [Cj,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [Cu,CQ,FM,Gg,GA,Ai,BJ,Cp] (n z [CF,CQ,FM,Gg,GA,Ai,BJ,Cp] z))) [CF,FM,Gb,Gg,GA,Ai,BJ,Cp] (n (n (n z [CF,FM,Gg,GA,Ai,BJ,Cp] z) [CQ,Dx,FM,Gg,GA,Ai,BJ,Cp] (n z [CQ,DI,FM,Gg,GA,Ai,Cd,Cp] z)) [CQ,DI,FM,Gg,GU,Ai,BJ,Cp] (n (n z [CQ,DI,FM,Gp,GA,Ai,BJ,Cp] z) [CQ,DT,FM,Gg,GA,Ai,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babba : t7babba.all (blocked 6 t6) = true := by
  decide +kernel
def t7babbb := (n (n (n (n (n z [CQ,DT,FM,Gp,GA,Ai,BJ,Cp] z) [CQ,Eq,FM,Gg,GA,Ai,BJ,Cp] (n z [CQ,EM,FM,Gg,GA,Ai,Cd,Cp] z)) [CQ,EM,FM,Gg,GU,Ai,BJ,Cp] (n (n z [CQ,EM,FM,Gp,GA,Ai,BJ,Cp] z) [CQ,Fi,FM,Gg,GA,Ai,BJ,Cp] (n z [CQ,FE,FM,Gg,GA,Ai,Cd,Cp] z))) [CQ,FE,FM,Gg,GU,Ai,BJ,Cp] (n (n (n z [CQ,FE,FM,Gp,GA,Ai,BJ,Cp] z) [CQ,FE,Gb,Gg,GA,Ai,BJ,Cp] (n z [CQ,FM,FT,Gg,GA,Ai,BJ,Cp] z)) [CQ,FM,FW,Gg,GA,Ai,BJ,Cp] (n (n z [CQ,FM,FX,Gg,GA,Ai,Cd,Cp] z) [CQ,FM,FX,Gg,GU,Ai,BJ,Cp] (n z [CQ,FM,FX,Gp,GA,Ai,BJ,Cp] z)))) [CQ,FM,Gb,Gg,Gv,Ai,BJ,Cp] (n (n (n (n z [CQ,FM,Gb,Gg,GA,Ai,BF,Cp] z) [CQ,FM,Gb,Gg,GA,Ai,BJ,Cp] (n z [CQ,FM,Gb,Gg,GA,Ai,BJ,CI] z)) [CQ,FM,Gb,Gg,GA,Ai,BJ,El] (n (n z [CQ,FM,Gb,Gg,GA,Ai,Cd,Cp] z) [CQ,FM,Gb,Gg,GA,Ai,Cp,CZ] (n z [CQ,FM,Gb,Gg,GA,Ai,Cp,Dk] z))) [CQ,FM,Gb,Gg,GA,Ai,Cp,DB] (n (n (n z [CQ,FM,Gb,Gg,GA,Ai,Cp,EF] z) [CQ,FM,Gb,Gg,GA,AA,BJ,Cp] (n z [CQ,FM,Gb,Gg,GA,BJ,Cp,EF] z)) [CQ,FM,Gb,Gg,GA,Cp,EF] (n (n z [CQ,FM,Gb,Gg,GU,Ai,BJ,Cp] z) [CQ,FM,Gb,Gg,Ai,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babbb : t7babbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7babb := (n t7babba [CQ,DT,FM,Gg,GU,Ai,BJ,Cp] t7babbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7babb : t7babb.all (blocked 6 t6) = true := by
  simp only [t7babb, ReplayTree.all, n, ht7babba, ht7babbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bab := (n t7baba [BB,FM,Gg,Ai,AO,BJ,CI] t7babb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bab : t7bab.all (blocked 6 t6) = true := by
  simp only [t7bab, ReplayTree.all, n, ht7baba, ht7babb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7ba := (n t7baa [BB,FM,Gg,GA,Ai,BJ,CI,DB] t7bab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7ba : t7ba.all (blocked 6 t6) = true := by
  simp only [t7ba, ReplayTree.all, n, ht7baa, ht7bab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbaaa := (n (n (n (n (n z [CQ,FM,Gb,Gg,Ai,Bo,BJ,Cp] z) [CQ,FM,Gb,Gg,Ai,BJ,Cp,El] (n z [CQ,FM,Gb,Gg,Ai,BJ,El] z)) [CQ,FM,Gb,Gp,GA,Ai,BJ,Cp] (n (n z [CQ,FM,Gg,Gk,GA,Ai,Cd,Cp] z) [CQ,FM,Gg,Gk,GU,Ai,BJ,Cp] (n z [CQ,FM,Gg,Gm,GA,Ai,BJ,Cp] z))) [CQ,FM,Gg,Gp,Gv,Ai,BJ,Cp] (n (n (n z [CQ,FM,Gg,Gp,GA,Ai,BF,Cp] z) [CQ,FM,Gg,Gp,GA,Ai,BJ,Cp] (n z [CQ,FM,Gg,Gp,GA,Ai,BJ,CI] z)) [CQ,FM,Gg,Gp,GA,Ai,BJ,El] (n (n z [CQ,FM,Gg,Gp,GA,Ai,Cd,Cp] z) [CQ,FM,Gg,Gp,GA,Ai,Cp,CZ] (n z [CQ,FM,Gg,Gp,GA,Ai,Cp,DB] z)))) [CQ,FM,Gg,Gp,GA,Ai,Cp,DK] (n (n (n (n z [CQ,FM,Gg,Gp,GA,Ai,Cp,EF] z) [CQ,FM,Gg,Gp,GA,AA,BJ,Cp] (n z [CQ,FM,Gg,Gp,GA,BJ,Cp,EF] z)) [CQ,FM,Gg,Gp,GA,Cp,EF] (n (n z [CQ,FM,Gg,Gp,GU,Ai,BJ,Cp] z) [CQ,FM,Gg,Gp,Ai,AO,BJ,Cp] (n z [CQ,FM,Gg,Gp,Ai,Bo,BJ,Cp] z))) [CQ,FM,Gg,Gp,Ai,Bx,BJ,Cp] (n (n (n z [CQ,FM,Gg,Gp,Ai,BJ,Cp,El] z) [CQ,FM,Gg,Gp,Ai,BJ,El] (n z [CQ,FM,Gg,Gr,GA,Ai,Cd,Cp] z)) [CQ,FM,Gg,Gr,GU,Ai,BJ,Cp] (n (n z [CQ,FM,Gg,Gu,GA,Ai,BJ,Cp] z) [CQ,FM,Gg,Gv,GA,Ai,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaaa : t7bbaaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbaab := (n (n (n (n (n z [CQ,FM,Gg,Gv,GU,Ai,BJ,Cp] z) [CQ,FM,Gg,Gv,Ai,BJ,Cd,Cp] (n z [CQ,FM,Gg,Gv,Ai,Cd,Cp] z)) [CQ,FM,Gg,GA,GM,Ai,BJ,Cp] (n (n z [CQ,FM,Gg,GA,GP,Ai,BJ,Cp] z) [CQ,FM,Gg,GA,GU,Ai,BF,Cp] (n z [CQ,FM,Gg,GA,GU,Ai,BJ,Cp] z))) [CQ,FM,Gg,GA,GU,Ai,BJ,CI] (n (n (n z [CQ,FM,Gg,GA,GU,Ai,BJ,El] z) [CQ,FM,Gg,GA,GU,Ai,Cd,Cp] (n z [CQ,FM,Gg,GA,GU,Ai,Cp,CZ] z)) [CQ,FM,Gg,GA,GU,Ai,Cp,DB] (n (n z [CQ,FM,Gg,GA,GU,Ai,Cp,EF] z) [CQ,FM,Gg,GA,GU,AA,BJ,Cp] (n z [CQ,FM,Gg,GA,GU,BJ,Cp,EF] z)))) [CQ,FM,Gg,GA,GU,Cp,EF] (n (n (n (n z [CQ,FM,Gg,GA,GZ,Ai,Cd,Cp] z) [CQ,FM,Gg,GA,Ai,Ak,Cd,Cp] (n z [CQ,FM,Gg,GA,Ai,Au,Cd,Cp] z)) [CQ,FM,Gg,GA,Ai,AA,Cd,Cp] (n (n z [CQ,FM,Gg,GA,Ai,AO,Cd,Cp] z) [CQ,FM,Gg,GA,Ai,AZ,BJ,Cp] (n z [CQ,FM,Gg,GA,Ai,Be,Cd,Cp] z))) [CQ,FM,Gg,GA,Ai,Bo,Cd,Cp] (n (n (n z [CQ,FM,Gg,GA,Ai,Bp,Cd,Cp] z) [CQ,FM,Gg,GA,Ai,Bx,BJ,Cp] (n z [CQ,FM,Gg,GA,Ai,BF,BW,Cp] z)) [CQ,FM,Gg,GA,Ai,BF,Cd,Cp] (n (n z [CQ,FM,Gg,GA,Ai,BJ,BW,Cp] z) [CQ,FM,Gg,GA,Ai,BJ,Ca,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaab : t7bbaab.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbaa := (n t7bbaaa [CQ,FM,Gg,Gv,GP,Ai,BJ,Cp] t7bbaab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaa : t7bbaa.all (blocked 6 t6) = true := by
  simp only [t7bbaa, ReplayTree.all, n, ht7bbaaa, ht7bbaab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbaba := (n (n (n (n (n z [CQ,FM,Gg,GA,Ai,BJ,Cd,CI] z) [CQ,FM,Gg,GA,Ai,BJ,Cd,El] (n z [CQ,FM,Gg,GA,Ai,BJ,Cp,Dk] z)) [CQ,FM,Gg,GA,Ai,BJ,Cp,DK] (n (n z [CQ,FM,Gg,GA,Ai,BJ,Cp,Ed] z) [CQ,FM,Gg,GA,Ai,BW,Cp] (n z [CQ,FM,Gg,GA,Ai,Ca,Cp] z))) [CQ,FM,Gg,GA,Ai,Cd,Cd,Cp] (n (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cl,Cp] z) [CQ,FM,Gg,GA,Ai,Cd,Cn,Cp] (n z [CQ,FM,Gg,GA,Ai,Cd,Cp] z)) [CQ,FM,Gg,GA,Ai,Cd,Cp,Cv] (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,CA] z) [CQ,FM,Gg,GA,Ai,Cd,Cp,CD] (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,CI] z)))) [CQ,FM,Gg,GA,Ai,Cd,Cp,CZ] (n (n (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,Dk] z) [CQ,FM,Gg,GA,Ai,Cd,Cp,Do] (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,Dz] z)) [CQ,FM,Gg,GA,Ai,Cd,Cp,DB] (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,DK] z) [CQ,FM,Gg,GA,Ai,Cd,Cp,DU] (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,Ed] z))) [CQ,FM,Gg,GA,Ai,Cd,Cp,El] (n (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,EF] z) [CQ,FM,Gg,GA,Ai,Cd,Cp,EO] (n z [CQ,FM,Gg,GA,Ai,Cd,Cp,EW] z)) [CQ,FM,Gg,GA,Ai,Cd,CI] (n (n z [CQ,FM,Gg,GA,Ai,Cp,CZ,Dk] z) [CQ,FM,Gg,GA,Ai,Cp,Dk] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbaba : t7bbaba.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbabb := (n (n (n (n (n z [CQ,FM,Gg,GA,Ai,Cp,DK] z) [CQ,FM,Gg,GA,AA,BJ,Cd,Cp] (n z [CQ,FM,Gg,GA,AA,Cd,Cp] z)) [CQ,FM,Gg,GA,BJ,Cd,Cp,EF] (n (n z [CQ,FM,Gg,GA,Cd,Cp,EF] z) [CQ,FM,Gg,GM,Ai,BJ,Cp] (n z [CQ,FM,Gg,GP,Ai,BJ,Cp] z))) [CQ,FM,Gg,GU,GU,Ai,BJ,Cp] (n (n (n z [CQ,FM,Gg,GU,GZ,Ai,BJ,Cp] z) [CQ,FM,Gg,GU,Hc,Ai,BJ,Cp] (n z [CQ,FM,Gg,GU,Ai,Ak,BJ,Cp] z)) [CQ,FM,Gg,GU,Ai,Au,BJ,Cp] (n (n z [CQ,FM,Gg,GU,Ai,Av,BJ,Cp] z) [CQ,FM,Gg,GU,Ai,AA,BJ,Cp] (n z [CQ,FM,Gg,GU,Ai,AO,BJ,Cp] z)))) [CQ,FM,Gg,GU,Ai,AZ,BJ,Cp] (n (n (n (n z [CQ,FM,Gg,GU,Ai,Be,BJ,Cp] z) [CQ,FM,Gg,GU,Ai,Bo,BJ,Cp] (n z [CQ,FM,Gg,GU,Ai,Bp,BJ,Cp] z)) [CQ,FM,Gg,GU,Ai,Bx,BJ,Cp] (n (n z [CQ,FM,Gg,GU,Ai,BF,BJ,Cp] z) [CQ,FM,Gg,GU,Ai,BF,Cp] (n z [CQ,FM,Gg,GU,Ai,BJ,Cd,Cp] z))) [CQ,FM,Gg,GU,Ai,BJ,Cl,Cp] (n (n (n z [CQ,FM,Gg,GU,Ai,BJ,Cp] z) [CQ,FM,Gg,GU,Ai,BJ,Cp,Cv] (n z [CQ,FM,Gg,GU,Ai,BJ,Cp,CA] z)) [CQ,FM,Gg,GU,Ai,BJ,Cp,CI] (n (n z [CQ,FM,Gg,GU,Ai,BJ,Cp,CZ] z) [CQ,FM,Gg,GU,Ai,BJ,Cp,Do] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbabb : t7bbabb.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbab := (n t7bbaba [CQ,FM,Gg,GA,Ai,Cp,DB,DK] t7bbabb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbab : t7bbab.all (blocked 6 t6) = true := by
  simp only [t7bbab, ReplayTree.all, n, ht7bbaba, ht7bbabb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bba := (n t7bbaa [CQ,FM,Gg,GA,Ai,BJ,Cd,Cp] t7bbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bba : t7bba.all (blocked 6 t6) = true := by
  simp only [t7bba, ReplayTree.all, n, ht7bbaa, ht7bbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbbaa := (n (n (n (n (n z [CQ,FM,Gg,GU,Ai,BJ,Cp,DB] z) [CQ,FM,Gg,GU,Ai,BJ,Cp,DU] (n z [CQ,FM,Gg,GU,Ai,BJ,Cp,Ed] z)) [CQ,FM,Gg,GU,Ai,BJ,Cp,El] (n (n z [CQ,FM,Gg,GU,Ai,BJ,Cp,Ev] z) [CQ,FM,Gg,GU,Ai,BJ,Cp,EF] (n z [CQ,FM,Gg,GU,Ai,BJ,Cp,EW] z))) [CQ,FM,Gg,GU,Ai,BJ,CI] (n (n (n z [CQ,FM,Gg,GU,Ai,BJ,El] z) [CQ,FM,Gg,GU,Ai,Cd,Cp] (n z [CQ,FM,Gg,GU,Ai,Cp,CZ] z)) [CQ,FM,Gg,GU,Ai,Cp,DB] (n (n z [CQ,FM,Gg,GU,Ai,Cp,EF] z) [CQ,FM,Gg,GU,AA,BJ,Cp] (n z [CQ,FM,Gg,Ai,AO,AZ,BJ,Cp] z)))) [CQ,FM,Gg,Ai,AO,BJ,Cd,Cp] (n (n (n (n z [CQ,FM,Gg,Ai,AO,Cd,Cp] z) [CQ,FM,Gg,Ai,AZ,BJ,Cp] (n z [CQ,FM,Gg,Ai,Bo,Bx,BJ,Cp] z)) [CQ,FM,Gg,Ai,Bo,BJ,Cd,Cp] (n (n z [CQ,FM,Gg,Ai,Bo,Cd,Cp] z) [CQ,FM,Gg,Ai,Bx,BJ,Cp] (n z [CQ,FM,Gg,Ai,BJ,Cd,Cp,El] z))) [CQ,FM,Gg,Ai,BJ,Cd,El] (n (n (n z [CQ,FM,Gg,Ai,Cd,Cp,El] z) [CQ,FM,Gk,Gp,GA,Ai,BJ,Cp] (n z [CQ,FM,Gm,GA,Ai,BJ,Cp] z)) [CQ,FM,Gp,Gp,GA,Ai,BJ,Cp] (n (n z [CQ,FM,Gp,Gr,GA,Ai,BJ,Cp] z) [CQ,FM,Gp,Gt,GA,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbaa : t7bbbaa.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbbab := (n (n (n (n (n z [CQ,FM,Gp,Gv,GA,Ai,BJ,Cp] z) [CQ,FM,Gp,Gv,Ai,BJ,Cp] (n z [CQ,FM,Gp,GA,GU,Ai,BJ,Cp] z)) [CQ,FM,Gp,GA,GZ,Ai,BJ,Cp] (n (n z [CQ,FM,Gp,GA,Ai,Ak,BJ,Cp] z) [CQ,FM,Gp,GA,Ai,Au,BJ,Cp] (n z [CQ,FM,Gp,GA,Ai,AA,BJ,Cp] z))) [CQ,FM,Gp,GA,Ai,AO,BJ,Cp] (n (n (n z [CQ,FM,Gp,GA,Ai,Be,BJ,Cp] z) [CQ,FM,Gp,GA,Ai,Bo,BJ,Cp] (n z [CQ,FM,Gp,GA,Ai,Bp,BJ,Cp] z)) [CQ,FM,Gp,GA,Ai,Bx,BJ,Cp] (n (n z [CQ,FM,Gp,GA,Ai,By,BJ,Cp] z) [CQ,FM,Gp,GA,Ai,BF,BJ,Cp] (n z [CQ,FM,Gp,GA,Ai,BF,Cp] z)))) [CQ,FM,Gp,GA,Ai,BJ,Cd,Cp] (n (n (n (n z [CQ,FM,Gp,GA,Ai,BJ,Cl,Cp] z) [CQ,FM,Gp,GA,Ai,BJ,Cp] (n z [CQ,FM,Gp,GA,Ai,BJ,Cp,Cv] z)) [CQ,FM,Gp,GA,Ai,BJ,Cp,CA] (n (n z [CQ,FM,Gp,GA,Ai,BJ,Cp,CI] z) [CQ,FM,Gp,GA,Ai,BJ,Cp,CZ] (n z [CQ,FM,Gp,GA,Ai,BJ,Cp,Do] z))) [CQ,FM,Gp,GA,Ai,BJ,Cp,Dz] (n (n (n z [CQ,FM,Gp,GA,Ai,BJ,Cp,DB] z) [CQ,FM,Gp,GA,Ai,BJ,Cp,DH] (n z [CQ,FM,Gp,GA,Ai,BJ,Cp,DK] z)) [CQ,FM,Gp,GA,Ai,BJ,Cp,DU] (n (n z [CQ,FM,Gp,GA,Ai,BJ,Cp,El] z) [CQ,FM,Gp,GA,Ai,BJ,Cp,EF] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbab : t7bbbab.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbba := (n t7bbbaa [CQ,FM,Gp,Gu,GA,Ai,BJ,Cp] t7bbbab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbba : t7bbba.all (blocked 6 t6) = true := by
  simp only [t7bbba, ReplayTree.all, n, ht7bbbaa, ht7bbbab, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbbba := (n (n (n (n (n z [CQ,FM,Gp,GA,Ai,BJ,CI] z) [CQ,FM,Gp,GA,Ai,Cd,Cp] (n z [CQ,FM,Gp,GA,Ai,Cp,CZ] z)) [CQ,FM,Gp,GA,Ai,Cp,DB] (n (n z [CQ,FM,Gp,GA,Ai,Cp,DK] z) [CQ,FM,Gp,GA,Ai,Cp,EF] (n z [CQ,FM,Gp,GA,AA,BJ,Cp] z))) [CQ,FM,Gp,GU,Ai,BJ,Cp] (n (n (n z [CQ,FM,Gp,Ai,AO,BJ,Cp] z) [CQ,FM,Gp,Ai,Bo,BJ,Cp] (n z [CQ,FM,Gp,Ai,Bx,BJ,Cp] z)) [CQ,FM,Gp,Ai,BJ,Cp,El] (n (n z [CQ,FW,Gg,GA,Ai,BJ,Cp] z) [CQ,FX,Gb,Gg,GA,Ai,BJ,Cp] (n z [CQ,Gb,Gg,GA,Ai,AO,BJ,Cp] z)))) [CQ,Gb,Gg,GA,Ai,Be,BJ,Cp] (n (n (n (n z [CQ,Gb,Gg,GA,Ai,BJ,Cp,CZ] z) [CQ,Gb,Gg,GA,Ai,BJ,Cp,Do] (n z [CQ,Gb,Gg,GA,Ai,Cp,CZ] z)) [CQ,Gb,Gg,Ai,AO,BJ,Cp] (n (n z [CQ,Gg,Gp,GA,Ai,AO,BJ,Cp] z) [CQ,Gg,Gp,GA,Ai,BJ,Cp,CZ] (n z [CQ,Gg,Gp,GA,Ai,Cp,CZ] z))) [CQ,Gg,Gp,Ai,AO,BJ,Cp] (n (n (n z [CQ,Gg,GA,GU,Ai,AO,BJ,Cp] z) [CQ,Gg,GA,GU,Ai,BJ,Cp,CZ] (n z [CQ,Gg,GA,GU,Ai,Cp,CZ] z)) [CQ,Gg,GA,Ai,AO,AZ,BJ,Cp] (n (n z [CQ,Gg,GA,Ai,AO,BJ,Cd,Cp] z) [CQ,Gg,GA,Ai,AO,Cd,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbba : t7bbbba.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbbbb := (n (n (n (n (n z [CQ,Gg,GA,Ai,BJ,Cp,CZ,Dk] z) [CQ,Gg,GA,Ai,Cd,Cp,CZ] (n z [CQ,Gg,GA,Ai,Cp,CZ,Dk] z)) [CQ,Gg,GU,Ai,AO,BJ,Cp] (n (n z [CQ,Gg,GU,Ai,BJ,Cp,CZ] z) [CQ,Gg,GU,Ai,Cp,CZ] (n z [CQ,Gg,Ai,AO,AZ,BJ,Cp] z))) [CQ,Gg,Ai,AO,BJ,Cd,Cp] (n (n (n z [CQ,Gg,Ai,AO,Cd,Cp] z) [FM,Gb,Gg,GA,Ai,AA,BJ,Cp] (n z [FM,Gb,Gg,GA,Ai,BJ,Cp,CI] z)) [FM,Gb,Gg,GA,Ai,BJ,CI] (n (n z [FM,Gb,Gg,GA,AA,BJ,Cp] z) [FM,Gg,Gp,GA,Ai,AA,BJ,Cp] z))) [FM,Gg,Gp,GA,Ai,BJ,Cp,CI] (n (n (n (n z [FM,Gg,Gp,GA,Ai,BJ,CI] z) [FM,Gg,Gp,GA,AA,BJ,Cp] (n z [FM,Gg,GA,GU,Ai,AA,BJ,Cp] z)) [FM,Gg,GA,GU,AA,BJ,Cp] (n (n z [FM,Gg,GA,Ai,BJ,Cd,Cp,CI] z) [FM,Gg,GA,Ai,BJ,Cd,CI] (n z [FM,Gg,GA,Ai,Cd,Cp,CI] z))) [FM,Gg,GA,Ai,Cd,CI] (n (n (n z [FM,Gg,GU,Ai,AA,BJ,Cp] z) [FM,Gg,GU,AA,BJ,Cp] (n z [FM,Gp,GA,Ai,AA,BJ,Cp] z)) [FM,Gp,GA,Ai,BJ,Cp,CI] (n (n z [FM,Gp,GA,Ai,BJ,CI] z) [FM,Gp,GA,AA,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbbb : t7bbbbb.all (blocked 6 t6) = true := by
  decide +kernel
def t7bbbb := (n t7bbbba [CQ,Gg,GA,Ai,BJ,Cd,Cp,CZ] t7bbbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbbb : t7bbbb.all (blocked 6 t6) = true := by
  simp only [t7bbbb, ReplayTree.all, n, ht7bbbba, ht7bbbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bbb := (n t7bbba [CQ,FM,Gp,GA,Ai,BJ,Cp,EW] t7bbbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bbb : t7bbb.all (blocked 6 t6) = true := by
  simp only [t7bbb, ReplayTree.all, n, ht7bbba, ht7bbbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7bb := (n t7bba [CQ,FM,Gg,GU,Ai,BJ,Cp,Dz] t7bbb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7bb : t7bb.all (blocked 6 t6) = true := by
  simp only [t7bb, ReplayTree.all, n, ht7bba, ht7bbb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7b := (n t7ba [CQ,FM,Gb,Gg,Ai,AZ,BJ,Cp] t7bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7b : t7b.all (blocked 6 t6) = true := by
  simp only [t7b, ReplayTree.all, n, ht7ba, ht7bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t7 := (n t7a [BB,CQ,Gg,GA,Ai,Cp,CZ,Fj] t7b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht7 : t7.all (blocked 6 t6) = true := by
  simp only [t7, ReplayTree.all, n, ht7a, ht7b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s7 : sound 7 t7 := layer_sound s6 ht7
def t8aa := (n (n (n (n (n z [Aa,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [Ab,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [Ci,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] (n z [Ep,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z)) [FO,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] (n (n (n z [Ga,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [Gl,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [Gw,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] (n z [GH,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z))) [Ac,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] (n (n (n (n z [Ay,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [AJ,BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z) [AJ,CQ,FM,Gg,GA,Ai,BJ,Cp] (n z [BB,CQ,DI,FM,Gg,GA,Ai,BJ,Cp] z)) [BB,CQ,DT,FM,Gg,GA,Ai,BJ,Cp] (n (n (n z [BB,CQ,EM,FM,Gg,GA,Ai,BJ,Cp] z) [BB,CQ,FE,FM,Gg,GA,Ai,BJ,Cp] z) [BB,CQ,FM,FX,Gg,GA,Ai,BJ,Cp] (n z [BB,CQ,FM,Gb,Gg,GA,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8aa : t8aa.all (blocked 7 t7) = true := by
  decide +kernel
def t8ab := (n (n (n (n (n z [BB,CQ,FM,Gg,Gp,GA,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,Gr,GA,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,Gv,GA,Ai,BJ,Cp] (n z [BB,CQ,FM,Gg,Gv,Ai,BJ,Cp] z)) [BB,CQ,FM,Gg,GA,GU,Ai,BJ,Cp] (n (n (n z [BB,CQ,FM,Gg,GA,GZ,Ai,BJ,Cp] z) [BB,CQ,FM,Gg,GA,Ai,Ak,BJ,Cp] z) [BB,CQ,FM,Gg,GA,Ai,Au,BJ,Cp] (n z [BB,CQ,FM,Gg,GA,Ai,AA,BJ,Cp] z))) [BB,CQ,FM,Gg,GA,Ai,AO,BJ,Cp] (n (n (n (n z [BB,CQ,FM,Gg,GA,Ai,Be,BJ,Cp] z) [BB,CQ,FM,Gg,GA,Ai,Bo,BJ,Cp] z) [BB,CQ,FM,Gg,GA,Ai,Bp,BJ,Cp] (n z [BB,CQ,FM,Gg,GA,Ai,BF,BJ,Cp] z)) [BB,CQ,FM,Gg,GA,Ai,BF,Cp] (n (n (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cd,Cp] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cl,Cp] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,Cv] (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,CA] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8ab : t8ab.all (blocked 7 t7) = true := by
  decide +kernel
def t8a := (n t8aa [BB,CQ,FM,Gg,Gk,GA,Ai,BJ,Cp] t8ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8a : t8a.all (blocked 7 t7) = true := by
  simp only [t8a, ReplayTree.all, n, ht8aa, ht8ab, Bool.true_and, Bool.and_true]
  decide +kernel
def t8ba := (n (n (n (n (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,CZ] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,Do] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,Dz] (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,DB] z)) [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,DU] (n (n (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,El] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,EF] z) [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,EW] (n z [BB,CQ,FM,Gg,GA,Ai,BJ,CI] z))) [BB,CQ,FM,Gg,GA,Ai,BJ,El] (n (n (n (n z [BB,CQ,FM,Gg,GA,Ai,Cd,Cp] z) [BB,CQ,FM,Gg,GA,Ai,Cp,CZ] z) [BB,CQ,FM,Gg,GA,Ai,Cp,DB] (n z [BB,CQ,FM,Gg,GA,Ai,Cp,EF] z)) [BB,CQ,FM,Gg,GA,AA,BJ,Cp] (n (n (n z [BB,CQ,FM,Gg,GA,BJ,Cp,EF] z) [BB,CQ,FM,Gg,GA,Cp,EF] z) [BB,CQ,FM,Gg,GU,Ai,BJ,Cp] (n z [BB,CQ,FM,Gg,Ai,AO,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8ba : t8ba.all (blocked 7 t7) = true := by
  decide +kernel
def t8bb := (n (n (n (n (n z [BB,CQ,FM,Gg,Ai,BJ,Cp,El] z) [BB,CQ,FM,Gg,Ai,BJ,El] z) [BB,CQ,FM,Gp,GA,Ai,BJ,Cp] (n z [BB,CQ,Gg,GA,Ai,AO,BJ,Cp] z)) [BB,CQ,Gg,GA,Ai,BJ,Cp,CZ] (n (n (n z [BB,CQ,Gg,GA,Ai,Cp,CZ] z) [BB,CQ,Gg,Ai,AO,BJ,Cp] z) [BB,FM,Gg,GA,Ai,AA,BJ,Cp] (n z [BB,FM,Gg,GA,Ai,BJ,Cp,CI] z))) [BB,FM,Gg,GA,Ai,BJ,CI] (n (n (n (n z [BB,FM,Gg,GA,AA,BJ,Cp] z) [CQ,FM,Gb,Gg,GA,Ai,BJ,Cp] z) [CQ,FM,Gg,Gp,GA,Ai,BJ,Cp] (n z [CQ,FM,Gg,GA,GU,Ai,BJ,Cp] z)) [CQ,FM,Gg,GA,Ai,BJ,Cd,Cp] (n (n z [CQ,FM,Gg,GA,Ai,Cd,Cp] z) [CQ,FM,Gg,GU,Ai,BJ,Cp] (n z [CQ,FM,Gp,GA,Ai,BJ,Cp] z))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8bb : t8bb.all (blocked 7 t7) = true := by
  decide +kernel
def t8b := (n t8ba [BB,CQ,FM,Gg,Ai,Bo,BJ,Cp] t8bb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8b : t8b.all (blocked 7 t7) = true := by
  simp only [t8b, ReplayTree.all, n, ht8ba, ht8bb, Bool.true_and, Bool.and_true]
  decide +kernel
def t8 := (n t8a [BB,CQ,FM,Gg,GA,Ai,BJ,Cp,CI] t8b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht8 : t8.all (blocked 7 t7) = true := by
  simp only [t8, ReplayTree.all, n, ht8a, ht8b, Bool.true_and, Bool.and_true]
  decide +kernel
theorem s8 : sound 8 t8 := layer_sound s7 ht8
def t9 := (n z [BB,CQ,FM,Gg,GA,Ai,BJ,Cp] z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ht9 : t9.all (blocked 8 t8) = true := by
  decide +kernel
theorem s9 : sound 9 t9 := layer_sound s8 ht9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_cover : inputs.sublists.all (fun l => cuts l != -1 || t9.find (sortedW l)) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 9 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hr' : live basicOps goal 9 l.toFinset := hlS ▸ hl3
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hh := List.all_eq_true.mp initial_cover l hmem
  have hit : t9.find (sortedW l) = true := by simpa [cuts_full hr'] using hh
  have perm := sorted_perm l
  exact s9 _ hit (perm.nodup_iff.mpr hnd) (by simpa only [List.toFinset_eq_of_perm _ _ perm] using hr')
end PEqualNP.Outside.L_meta_20393_aux.Donor


namespace PEqualNP.Outside.L_meta_20393_aux.Pin

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool



def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp


theorem simplify_nonot (op : GateOp) (hop : op ≠ GateOp.not) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op ≠ GateOp.not := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp)
  · exact absurd rfl hop
  · simp at hg
  · simp at hg

theorem elim_nonot (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, g.op ≠ GateOp.not) → (∀ g ∈ acc.2, g.op ≠ GateOp.not) →
    ∀ g ∈ (elim n gs acc).2, g.op ≠ GateOp.not := by
  induction gs with
  | nil => intro acc _ h; exact h
  | cons g gs ih =>
    intro acc hg h
    apply ih (elimStep n acc g) (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_nonot _ (hg g List.mem_cons_self) _ _ g' (by simpa using h1)
theorem mono_primitives {C : Circuit} (hm : Monotone2 C) :
    FanInTwo C ∧ ∀ g ∈ C.gates, g.op ≠ GateOp.not := by
  constructor
  · intro g hg
    obtain ⟨hh,hd⟩ := hm _ hg
    refine ⟨?_,hd⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh ⊢
    tauto
  · intro g hg h
    have hh := (hm g hg).1
    simp [h] at hh

def MonSize (n : ℕ) (f : BFn n) (s : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : MonSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ MonSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, hm, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  obtain ⟨ok, noNot⟩ := mono_primitives hm
  set gs := C.gates with hgs
  have hnok : ∀ g ∈ gs, NOk g := fun g hg =>
    ⟨ok g hg, fun hgnot => False.elim (noNot g hg hgnot)⟩
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x :=
    fun x => hev x
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    have hmono : Monotone2 (⟨acc.2, j⟩ : Circuit) := by
      intro g hg
      obtain ⟨hh,hd⟩ := elim_ok n gs (initStats n b, []) (by simp) g hg
      have hh' := elim_nonot n gs (initStats n b, []) noNot (by simp) g hg
      refine ⟨?_,hd⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
      tauto
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, hmono, le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this


def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def ExtendsBits (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

theorem gate_map_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (ins : List ℕ) (x y : List Bool) (h : ExtendsBits x y) :
    op.eval (ins.map fun i => x.getD i false) = true →
      op.eval (ins.map fun i => y.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    exact fun hall i hi => h.2 i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, ht⟩
    exact ⟨i, hi, h.2 i ht⟩

theorem getD_snoc (x : List Bool) (b : Bool) : (x ++ [b]).getD x.length false = b := by
  simp

theorem gate_step_mono (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (h : ExtendsBits x y) : ExtendsBits (step x g) (step y g) := by
  refine ⟨by simp [step, h.1], ?_⟩
  intro i hi
  rcases lt_trichotomy i x.length with hlt | heq | hgt
  · rw [step, List.getD_append _ _ _ _ hlt] at hi
    rw [step, List.getD_append _ _ _ _ (by rw [← h.1]; exact hlt)]
    exact h.2 i hi
  · subst i
    rw [step, getD_snoc] at hi
    rw [h.1, step, getD_snoc]
    exact gate_map_mono g.op hop g.inputs x y h hi
  · rw [List.getD_eq_default _ _ (by simp [step]; omega)] at hi
    contradiction

theorem gates_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hxy : ExtendsBits x y) :
    ExtendsBits (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact hxy
  | cons g gs ih =>
    have ht : ∀ k ∈ gs, k.op = GateOp.and ∨ k.op = GateOp.or :=
      fun k hk => hgs k (List.mem_cons_of_mem _ hk)
    exact ih ht _ _ (gate_step_mono g (hgs g (by simp)) x y hxy)

theorem circuit_mono (C : Circuit) (hC : Monotone2 C) (x y : List Bool)
    (hxy : ExtendsBits x y) (hx : C.eval x = true) : C.eval y = true := by
  have hop g (hg : g ∈ C.gates) : g.op = GateOp.and ∨ g.op = GateOp.or := by
    simpa using (hC g hg).1
  exact (gates_mono C.gates hop x y hxy).2 C.output hx


def full (u : Fin 4) (v : Fin 5) : Fin 9 → Bool :=
  Fin.append (fun i => decide (i = u)) (fun i => decide (i = v))

def small (u v : Fin 4) : Fin 8 → Bool :=
  Fin.append (fun i => decide (i = u)) (fun i => decide (i = v))

def singleton : Fin 9 → Bool := fun i => decide (i = 0)

theorem list_full (u : Fin 4) (v : Fin 5) : List.ofFn (full u v) = oneEach u v := by
  rw [full, List.ofFn_fin_append]
  rfl

theorem list_small (u v : Fin 4) : List.ofFn (small u v) = oneEach u v := by
  rw [small, List.ofFn_fin_append]
  rfl

theorem intrinsicMinor :
    RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (103730 : ℕ).testBit (5 * u.val + v.val)) 10 →
    RepSizeAtMost (fun u v : Fin 4 => (13714 : ℕ).testBit (4 * u.val + v.val)) 9 := by
  rintro ⟨C,hm,hs,hr⟩
  let f : BFn 9 := fun x => C.eval (List.ofFn x)
  have rep (u : Fin 4) (v : Fin 5) : f (full u v) = (103730 : ℕ).testBit (5*u.val+v.val) := by
    change C.eval (List.ofFn (full u v)) = _
    rw [list_full]
    exact hr u v
  have r00 : f (full 0 0) = false := (rep 0 0).trans (by decide)
  have r04 : f (full 0 4) = true := (rep 0 4).trans (by decide)
  have r01 : f (full 0 1) = true := (rep 0 1).trans (by decide)
  have hsub : ExtendsBits (List.ofFn singleton) (List.ofFn (full 0 0)) := by
    refine ⟨by simp, ?_⟩
    intro i
    by_cases hi : i < 9
    · interval_cases i <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]
      simp
  have hsingle : f singleton = false := by
    cases he : f singleton with
    | false => rfl
    | true =>
      have he' := circuit_mono C hm _ _ hsub he
      change f (full 0 0) = true at he'
      simp [r00] at he'
  have hswitch : Function.update singleton (Fin.last 8) (!singleton (Fin.last 8)) = full 0 4 := by
    decide +kernel
  have hsnoc : ∀ u v : Fin 4, Fin.snoc (small u v) false = full u (Fin.castLE (by decide) v) := by
    decide +kernel
  have hdep : ∃ x : Fin 9 → Bool, f (Function.update x (Fin.last 8) (!x (Fin.last 8))) ≠ f x :=
    ⟨singleton, by rw [hswitch, r04, hsingle]; decide⟩
  have hnc : ∃ y y' : Fin 8 → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false) := by
    refine ⟨small 0 1, small 0 0, ?_⟩
    rw [hsnoc, hsnoc]
    change f (full 0 1) ≠ f (full 0 0)
    rw [r01,r00]
    decide
  obtain ⟨k,hk,D,hd,hsd,hev⟩ := gate_elim_one 8 f false 10 hdep hnc ⟨C,hm,hs,fun _ => rfl⟩
  have hmask : ∀ u v : Fin 4, (103730 : ℕ).testBit (5 * u.val + (Fin.castLE (by decide : 4 ≤ 5) v).val) =
      (13714 : ℕ).testBit (4 * u.val + v.val) := by decide +kernel
  refine ⟨D,hd,by omega,?_⟩
  intro u v
  rw [← list_small, hev]
  change f (Fin.snoc (small u v) false) = (13714 : ℕ).testBit (4 * u.val + v.val)
  exact (congrArg f (hsnoc u v)).trans ((rep u _).trans (hmask u v))

end PEqualNP.Outside.L_meta_20393_aux.Pin

namespace PEqualNP.Outside.L_meta_20393_aux
theorem donorFloor : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (103730 : ℕ).testBit (5 * u.val + v.val)) 10) := by
  intro h
  obtain ⟨C,hm,hs,hr⟩ := PEqualNP.Outside.L_meta_20393_aux.Pin.intrinsicMinor h
  exact PEqualNP.Outside.L_meta_20393_aux.Donor.no_small C hm hs hr

end PEqualNP.Outside.L_meta_20393_aux

namespace PEqualNP.Outside.L_meta_20393_aux.Pin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def bank {r c : Nat} (u : Fin r) (bits : Fin c → Bool) : Fin (r+c) → Bool :=
  Fin.append (fun i => decide (i = u)) bits

def hot {c : Nat} (v : Fin c) : Fin c → Bool := fun i => decide (i = v)

theorem bank_list {r c : Nat} (u : Fin r) (v : Fin c) :
    List.ofFn (bank u (hot v)) = oneEach u v := by
  rw [bank, List.ofFn_fin_append]
  rfl

theorem hot_cast {c : Nat} (v : Fin c) :
    hot v.castSucc = Fin.snoc (hot v) false := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hot]
  intro eq
  have hv := congrArg Fin.val eq
  change c = v.val at hv
  omega

theorem hot_last (c : Nat) :
    hot (Fin.last c) = Fin.snoc (fun _ : Fin c => false) true := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hot]

theorem withLast {r c : Nat} (u : Fin r) (x : Fin c → Bool) (b : Bool) :
    List.ofFn (Fin.snoc (bank u x) b) = List.ofFn (bank u (Fin.snoc x b)) := by
  rw [ofFn_snoc, bank, List.ofFn_fin_append, bank, List.ofFn_fin_append, ofFn_snoc, List.append_assoc]

theorem castRow {r c : Nat} (u : Fin r) (v : Fin c) :
    List.ofFn (Fin.snoc (bank u (hot v)) false) = oneEach u v.castSucc := by
  rw [withLast, ← hot_cast, bank_list]

theorem lastRow {r c : Nat} (u : Fin r) :
    List.ofFn (Fin.snoc (bank u (fun _ : Fin c => false)) true) = oneEach u (Fin.last c) := by
  rw [withLast, ← hot_last, bank_list]

theorem extends_ofFn {n : Nat} {a b : Fin n → Bool} (h : ∀ i, a i = true → b i = true) :
    ExtendsBits (List.ofFn a) (List.ofFn b) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hi : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simpa using h ⟨i,hi⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp

theorem extends_row {r c : Nat} (u : Fin r) (v : Fin c) :
    ExtendsBits (List.ofFn (Fin.snoc (bank u (fun _ : Fin c => false)) false))
      (List.ofFn (Fin.snoc (bank u (hot v)) false)) := by
  apply extends_ofFn
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.snoc_castSucc]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [bank]

theorem toggleLast {n : Nat} (v : Fin n → Bool) :
    Function.update (Fin.snoc v false : Fin (n+1) → Bool) (Fin.last n) (!((Fin.snoc v false : Fin (n+1) → Bool) (Fin.last n))) = (Fin.snoc v true : Fin (n+1) → Bool) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem paidColumn {r c s : Nat} (A : Fin r → Fin (c+1) → Bool)
    (u p : Fin r) (z q : Fin c) (hlast : A u (Fin.last c) = true)
    (hzero : A u z.castSucc = false) (hpos : A p q.castSucc = true)
    (h : RepSizeAtMost A s) :
    ∃ k, k+1 ≤ s ∧ RepSizeAtMost (fun i (v : Fin c) => A i v.castSucc) k := by
  obtain ⟨C,hm,hs,rep⟩ := h
  let n := r+c
  let f : BFn (n+1) := fun x => C.eval (List.ofFn x)
  let bare : Fin n → Bool := bank u (fun _ : Fin c => false)
  have old (i : Fin r) (v : Fin c) : f (Fin.snoc (bank i (hot v)) false) = A i v.castSucc := by
    change C.eval (List.ofFn (Fin.snoc (bank i (hot v)) false)) = _
    rw [castRow]
    exact rep i v.castSucc
  have yes : f (Fin.snoc bare true) = true := by
    change C.eval (List.ofFn (Fin.snoc (bank u (fun _ : Fin c => false)) true)) = true
    rw [lastRow,rep,hlast]
  have no : f (Fin.snoc bare false) = false := by
    cases hv : f (Fin.snoc bare false) with
    | false => rfl
    | true =>
      have bad := circuit_mono C hm _ _ (extends_row u z) hv
      change f (Fin.snoc (bank u (hot z)) false) = true at bad
      rw [old,hzero] at bad
      contradiction
  have dep : ∃ x : Fin (n+1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x := by
    refine ⟨Fin.snoc bare false, ?_⟩
    rw [toggleLast,yes,no]
    decide
  have nc : ∃ x y : Fin n → Bool, f (Fin.snoc x false) ≠ f (Fin.snoc y false) := by
    refine ⟨bank p (hot q),bank u (hot z),?_⟩
    rw [old,old,hpos,hzero]
    decide
  obtain ⟨k,hk,D,hd,hsize,ev⟩ := gate_elim_one n f false s dep nc ⟨C,hm,hs,fun _ => rfl⟩
  refine ⟨k,hk,D,hd,hsize,?_⟩
  intro i v
  rw [← bank_list,ev]
  exact old i v
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : MonSize n h s) : MonSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this


theorem rectIso {r c r' c' s : Nat} (A : Fin r → Fin c → Bool) (B : Fin r' → Fin c' → Bool)
    (π : Fin (r+c) → Fin (r'+c')) (row : Fin r' → Fin c' → Fin r) (col : Fin r' → Fin c' → Fin c)
    (hp : ∀ u v, bank u (hot v) ∘ π = bank (row u v) (hot (col u v)))
    (hb : ∀ u v, A (row u v) (col u v) = B u v) (h : RepSizeAtMost A s) : RepSizeAtMost B s := by
  obtain ⟨C,hm,hs,hr⟩ := h
  let f : BFn (r+c) := fun x => C.eval (List.ofFn x)
  obtain ⟨D,hd,hsd,hev⟩ := relabel_size π f s ⟨C,hm,hs,fun _ => rfl⟩
  refine ⟨D,hd,hsd,?_⟩
  intro u v
  rw [← bank_list,hev]
  change f (bank u (hot v) ∘ π) = B u v
  rw [hp]
  change C.eval (List.ofFn (bank (row u v) (hot (col u v)))) = _
  rw [bank_list]
  exact (hr _ _).trans (hb u v)

def tbl (r c w : Nat) (i : Fin r) (j : Fin c) := w.testBit (c*i.val+j.val)

theorem paidMinor {s : Nat} (h0 : RepSizeAtMost (tbl 8 8 10691974706225816370) s) :
    ∃ k, k+7 ≤ s ∧ RepSizeAtMost (tbl 4 5 103730) k := by
  have h1 := rectIso (tbl 8 8 10691974706225816370) (tbl 8 8 2794541123551701330) (![0,4,1,2,3,5,6,7,11,12,13,8,9,14,15,10] : Fin 16 → Fin 16) (fun u _ => (![0,2,3,4,1,5,6,7] : Fin 8 → Fin 8) u) (fun _ v => (![3,4,7,0,1,2,5,6] : Fin 8 → Fin 8) v) (by decide +kernel) (by decide +kernel) h0
  obtain ⟨k1,cost1,h2a⟩ := paidColumn (c := 7) (tbl 8 8 2794541123551701330) 2 0 1 1 (by decide) (by decide) (by decide) h1
  have eq1 : (fun i (v : Fin 7) => (tbl 8 8 2794541123551701330) i v.castSucc) = (tbl 8 7 21710567913903314) := by decide +kernel
  rw [eq1] at h2a
  have h2 := h2a
  obtain ⟨k2,cost2,h3a⟩ := paidColumn (c := 6) (tbl 8 7 21710567913903314) 0 0 0 1 (by decide) (by decide) (by decide) h2
  have eq2 : (fun i (v : Fin 6) => (tbl 8 7 21710567913903314) i v.castSucc) = (tbl 8 6 167731761273426) := by decide +kernel
  rw [eq2] at h3a
  have h3 := h3a
  obtain ⟨k3,cost3,h4a⟩ := paidColumn (c := 5) (tbl 8 6 167731761273426) 1 0 1 1 (by decide) (by decide) (by decide) h3
  have eq3 : (fun i (v : Fin 5) => (tbl 8 6 167731761273426) i v.castSucc) = (tbl 8 5 215444722994) := by decide +kernel
  rw [eq3] at h4a
  have h4 := h4a
  have h5 := rectIso (tbl 8 5 215444722994) (tbl 5 8 211839912206) (![5,6,7,8,9,10,11,12,0,1,2,3,4] : Fin 13 → Fin 13) (fun _ v => v) (fun u _ => u) (by decide +kernel) (by decide +kernel) h4
  obtain ⟨k4,cost4,h6a⟩ := paidColumn (c := 7) (tbl 5 8 211839912206) 1 0 1 1 (by decide) (by decide) (by decide) h5
  have eq4 : (fun i (v : Fin 7) => (tbl 5 8 211839912206) i v.castSucc) = (tbl 5 7 13325894798) := by decide +kernel
  rw [eq4] at h6a
  have h6 := h6a
  obtain ⟨k5,cost5,h7a⟩ := paidColumn (c := 6) (tbl 5 7 13325894798) 3 0 0 1 (by decide) (by decide) (by decide) h6
  have eq5 : (fun i (v : Fin 6) => (tbl 5 7 13325894798) i v.castSucc) = (tbl 5 6 826950222) := by decide +kernel
  rw [eq5] at h7a
  have h7 := h7a
  obtain ⟨k6,cost6,h8a⟩ := paidColumn (c := 5) (tbl 5 6 826950222) 2 0 0 1 (by decide) (by decide) (by decide) h7
  have eq6 : (fun i (v : Fin 5) => (tbl 5 6 826950222) i v.castSucc) = (tbl 5 5 18420014) := by decide +kernel
  rw [eq6] at h8a
  have h8 := h8a
  obtain ⟨k7,cost7,h9a⟩ := paidColumn (c := 4) (tbl 5 5 18420014) 3 0 0 1 (by decide) (by decide) (by decide) h8
  have eq7 : (fun i (v : Fin 4) => (tbl 5 5 18420014) i v.castSucc) = (tbl 5 4 74910) := by decide +kernel
  rw [eq7] at h9a
  have h9 := h9a
  have h10 := rectIso (tbl 5 4 74910) (tbl 4 5 103730) (![4,5,6,7,8,0,1,2,3] : Fin 9 → Fin 9) (fun _ v => v) (fun u _ => u) (by decide +kernel) (by decide +kernel) h9
  exact ⟨k7,by omega,h10⟩

end PEqualNP.Outside.L_meta_20393_aux.Pin

theorem PEqualNP.Outside.L_meta_20393 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (10691974706225816370 : ℕ).testBit (8 * u.val + v.val)) 17) := by
  intro h
  obtain ⟨k,hk,D,hd,hsize,hr⟩ := PEqualNP.Outside.L_meta_20393_aux.Pin.paidMinor h
  exact PEqualNP.Outside.L_meta_20393_aux.donorFloor ⟨D,hd,by omega,hr⟩
