import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69753.Packed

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

abbrev W := BitVec 312

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 156 := ((x >>> 156) &&& ~~~x).setWidth 156

def cuts (ws : List W) : BitVec 156 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 156) ++ (0 : BitVec 156)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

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

def differs (i : Fin 156) (w : W) : Prop :=
  w.getLsbD (156 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 156) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (156 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (156 + i.val) <;> cases b.getLsbD i.val <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem goal_differs : ∀ i : Fin 156, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 156) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 312 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 156)[j]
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

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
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
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def rowPin : Array W := #[
(BitVec.ofNat 312 0),
(BitVec.ofNat 312 ((0xffffff0070070 * 2^64 + 0x700700700700700) * 2^64 + 0x7007007007007007)),
(BitVec.ofNat 312 (((0xfff * 2^64 + 0xfff0000000380380) * 2^64 + 0x3803803803803803) * 2^64 + 0x8038038038038038)),
(BitVec.ofNat 312 (((0xfff * 2^64 + 0xfffffffff03f03f0) * 2^64 + 0x3f03f03f03f03f03) * 2^64 + 0xf03f03f03f03f03f)),
(BitVec.ofNat 312 (((0xfffffffff000 * 2^64 + 0xc00c00) * 2^64 + 0xc00c00c00c00c00c) * 2^64 + 0xc00c00c00c00c0)),
(BitVec.ofNat 312 (((0xfffffffff000 * 2^64 + 0xffffff0c70c70) * 2^64 + 0xc70c70c70c70c70c) * 2^64 + 0x70c70c70c70c70c7)),
(BitVec.ofNat 312 (((0xffffffffffff * 2^64 + 0xfff0000000f80f80) * 2^64 + 0xf80f80f80f80f80f) * 2^64 + 0x80f80f80f80f80f8)),
(BitVec.ofNat 312 (((0xffffffffffff * 2^64 + 0xfffffffff0ff0ff0) * 2^64 + 0xff0ff0ff0ff0ff0f) * 2^64 + 0xf0ff0ff0ff0ff0ff)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000000) * 2^64 + 0x3003003) * 2^64 + 0x30030030030030) * 2^64 + 0x300300300300300)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000000) * 2^64 + 0xffffff3073073) * 2^64 + 0x730730730730730) * 2^64 + 0x7307307307307307)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xfff0000003383383) * 2^64 + 0x3833833833833833) * 2^64 + 0x8338338338338338)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xfffffffff33f33f3) * 2^64 + 0x3f33f33f33f33f33) * 2^64 + 0xf33f33f33f33f33f)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0x3c03c03) * 2^64 + 0xc03c03c03c03c03c) * 2^64 + 0x3c03c03c03c03c0)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xffffff3c73c73) * 2^64 + 0xc73c73c73c73c73c) * 2^64 + 0x73c73c73c73c73c7)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfff0000003f83f83) * 2^64 + 0xf83f83f83f83f83f) * 2^64 + 0x83f83f83f83f83f8)),
(BitVec.ofNat 312 ((((0xfffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfffffffff3ff3ff3) * 2^64 + 0xff3ff3ff3ff3ff3f) * 2^64 + 0xf3ff3ff3ff3ff3ff)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0x0) * 2^64 + 0xc00c00c) * 2^64 + 0xc00c00c00c00c0) * 2^64 + 0xc00c00c00c00c00)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0x0) * 2^64 + 0xffffffc07c07c) * 2^64 + 0x7c07c07c07c07c0) * 2^64 + 0x7c07c07c07c07c07)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfff) * 2^64 + 0xfff000000c38c38c) * 2^64 + 0x38c38c38c38c38c3) * 2^64 + 0x8c38c38c38c38c38)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfff) * 2^64 + 0xfffffffffc3fc3fc) * 2^64 + 0x3fc3fc3fc3fc3fc3) * 2^64 + 0xfc3fc3fc3fc3fc3f)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfffffffff000) * 2^64 + 0xcc0cc0c) * 2^64 + 0xc0cc0cc0cc0cc0cc) * 2^64 + 0xcc0cc0cc0cc0cc0)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xfffffffff000) * 2^64 + 0xffffffcc7cc7c) * 2^64 + 0xc7cc7cc7cc7cc7cc) * 2^64 + 0x7cc7cc7cc7cc7cc7)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xffffffffffff) * 2^64 + 0xfff000000cf8cf8c) * 2^64 + 0xf8cf8cf8cf8cf8cf) * 2^64 + 0x8cf8cf8cf8cf8cf8)),
(BitVec.ofNat 312 ((((0xfffffffff00000 * 2^64 + 0xffffffffffff) * 2^64 + 0xfffffffffcffcffc) * 2^64 + 0xffcffcffcffcffcf) * 2^64 + 0xfcffcffcffcffcff)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000000) * 2^64 + 0xf00f00f) * 2^64 + 0xf00f00f00f00f0) * 2^64 + 0xf00f00f00f00f00)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000000) * 2^64 + 0xfffffff07f07f) * 2^64 + 0x7f07f07f07f07f0) * 2^64 + 0x7f07f07f07f07f07)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xfff000000f38f38f) * 2^64 + 0x38f38f38f38f38f3) * 2^64 + 0x8f38f38f38f38f38)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffff000000000fff) * 2^64 + 0xffffffffff3ff3ff) * 2^64 + 0x3ff3ff3ff3ff3ff3) * 2^64 + 0xff3ff3ff3ff3ff3f)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xfc0fc0f) * 2^64 + 0xc0fc0fc0fc0fc0fc) * 2^64 + 0xfc0fc0fc0fc0fc0)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xfffffffc7fc7f) * 2^64 + 0xc7fc7fc7fc7fc7fc) * 2^64 + 0x7fc7fc7fc7fc7fc7)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfff000000ff8ff8f) * 2^64 + 0xf8ff8ff8ff8ff8ff) * 2^64 + 0x8ff8ff8ff8ff8ff8)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff))]
def colPin : Array W := #[
(BitVec.ofNat 312 0),
(BitVec.ofNat 312 ((((0xfff00000 * 2^64 + 0xfff000) * 2^64 + 0xfff1081081) * 2^64 + 0x810810810810810) * 2^64 + 0x8108108108108108)),
(BitVec.ofNat 312 (((0xfff000000000000 * 2^64 + 0xfff0004504504) * 2^64 + 0x5045045045045045) * 2^64 + 0x450450450450450)),
(BitVec.ofNat 312 ((((0xfff00000 * 2^64 + 0xfff000000fff000) * 2^64 + 0xffffff5585585) * 2^64 + 0x5855855855855855) * 2^64 + 0x8558558558558558)),
(BitVec.ofNat 312 ((((0xff * 2^64 + 0xf000000fff000000) * 2^64 + 0xfff0000008018018) * 2^64 + 0x180180180180180) * 2^64 + 0x1801801801801801)),
(BitVec.ofNat 312 ((((0xfff000ff * 2^64 + 0xf000000ffffff000) * 2^64 + 0xfff000fff9099099) * 2^64 + 0x990990990990990) * 2^64 + 0x9909909909909909)),
(BitVec.ofNat 312 ((((0xff * 2^64 + 0xffff000fff000000) * 2^64 + 0xffffff000c51c51c) * 2^64 + 0x51c51c51c51c51c5) * 2^64 + 0x1c51c51c51c51c51)),
(BitVec.ofNat 312 ((((0xfff000ff * 2^64 + 0xffff000ffffff000) * 2^64 + 0xfffffffffd59d59d) * 2^64 + 0x59d59d59d59d59d5) * 2^64 + 0x9d59d59d59d59d59)),
(BitVec.ofNat 312 ((((0xfff00000000 * 2^64 + 0xfff) * 2^64 + 0x2822822) * 2^64 + 0x8228228228228228) * 2^64 + 0x2282282282282282)),
(BitVec.ofNat 312 ((((0xffffff00000 * 2^64 + 0xffffff) * 2^64 + 0xfff38a38a3) * 2^64 + 0x8a38a38a38a38a38) * 2^64 + 0xa38a38a38a38a38a)),
(BitVec.ofNat 312 ((((0xfff00000000 * 2^64 + 0xfff000000000fff) * 2^64 + 0xfff0006d26d26) * 2^64 + 0xd26d26d26d26d26d) * 2^64 + 0x26d26d26d26d26d2)),
(BitVec.ofNat 312 ((((0xffffff00000 * 2^64 + 0xfff000000ffffff) * 2^64 + 0xffffff7da7da7) * 2^64 + 0xda7da7da7da7da7d) * 2^64 + 0xa7da7da7da7da7da)),
(BitVec.ofNat 312 ((((0xfff000000ff * 2^64 + 0xf000000fff000fff) * 2^64 + 0xfff000000a83a83a) * 2^64 + 0x83a83a83a83a83a8) * 2^64 + 0x3a83a83a83a83a83)),
(BitVec.ofNat 312 ((((0xffffff000ff * 2^64 + 0xf000000fffffffff) * 2^64 + 0xfff000fffb8bb8bb) * 2^64 + 0x8bb8bb8bb8bb8bb8) * 2^64 + 0xbb8bb8bb8bb8bb8b)),
(BitVec.ofNat 312 ((((0xfff000000ff * 2^64 + 0xffff000fff000fff) * 2^64 + 0xffffff000ed3ed3e) * 2^64 + 0xd3ed3ed3ed3ed3ed) * 2^64 + 0x3ed3ed3ed3ed3ed3)),
(BitVec.ofNat 312 ((((0xffffff000ff * 2^64 + 0xffff000fffffffff) * 2^64 + 0xffffffffffdbfdbf) * 2^64 + 0xdbfdbfdbfdbfdbfd) * 2^64 + 0xbfdbfdbfdbfdbfdb)),
(BitVec.ofNat 312 ((((0xfff000000fff00 * 2^64 + 0xfff000000000) * 2^64 + 0x240240) * 2^64 + 0x2402402402402402) * 2^64 + 0x4024024024024024)),
(BitVec.ofNat 312 ((((0xfff000ffffff00 * 2^64 + 0xfff000fff000) * 2^64 + 0xfff12c12c1) * 2^64 + 0x2c12c12c12c12c12) * 2^64 + 0xc12c12c12c12c12c)),
(BitVec.ofNat 312 ((((0xfff000000fff00 * 2^64 + 0xffffff000000000) * 2^64 + 0xfff0004744744) * 2^64 + 0x7447447447447447) * 2^64 + 0x4474474474474474)),
(BitVec.ofNat 312 ((((0xfff000ffffff00 * 2^64 + 0xffffff000fff000) * 2^64 + 0xffffff57c57c5) * 2^64 + 0x7c57c57c57c57c57) * 2^64 + 0xc57c57c57c57c57c)),
(BitVec.ofNat 312 ((((0xfff000000fffff * 2^64 + 0xf000ffffff000000) * 2^64 + 0xfff0000008258258) * 2^64 + 0x2582582582582582) * 2^64 + 0x5825825825825825)),
(BitVec.ofNat 312 ((((0xfff000ffffffff * 2^64 + 0xf000fffffffff000) * 2^64 + 0xfff000fff92d92d9) * 2^64 + 0x2d92d92d92d92d92) * 2^64 + 0xd92d92d92d92d92d)),
(BitVec.ofNat 312 ((((0xfff000000fffff * 2^64 + 0xffffffffff000000) * 2^64 + 0xffffff000c75c75c) * 2^64 + 0x75c75c75c75c75c7) * 2^64 + 0x5c75c75c75c75c75)),
(BitVec.ofNat 312 ((((0xfff000ffffffff * 2^64 + 0xfffffffffffff000) * 2^64 + 0xfffffffffd7dd7dd) * 2^64 + 0x7dd7dd7dd7dd7dd7) * 2^64 + 0xdd7dd7dd7dd7dd7d)),
(BitVec.ofNat 312 ((((0xffffff000fff00 * 2^64 + 0xfff000000fff) * 2^64 + 0x2a62a62) * 2^64 + 0xa62a62a62a62a62a) * 2^64 + 0x62a62a62a62a62a6)),
(BitVec.ofNat 312 ((((0xffffffffffff00 * 2^64 + 0xfff000ffffff) * 2^64 + 0xfff3ae3ae3) * 2^64 + 0xae3ae3ae3ae3ae3a) * 2^64 + 0xe3ae3ae3ae3ae3ae)),
(BitVec.ofNat 312 ((((0xffffff000fff00 * 2^64 + 0xffffff000000fff) * 2^64 + 0xfff0006f66f66) * 2^64 + 0xf66f66f66f66f66f) * 2^64 + 0x66f66f66f66f66f6)),
(BitVec.ofNat 312 ((((0xffffffffffff00 * 2^64 + 0xffffff000ffffff) * 2^64 + 0xffffff7fe7fe7) * 2^64 + 0xfe7fe7fe7fe7fe7f) * 2^64 + 0xe7fe7fe7fe7fe7fe)),
(BitVec.ofNat 312 ((((0xffffff000fffff * 2^64 + 0xf000ffffff000fff) * 2^64 + 0xfff000000aa7aa7a) * 2^64 + 0xa7aa7aa7aa7aa7aa) * 2^64 + 0x7aa7aa7aa7aa7aa7)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xf000ffffffffffff) * 2^64 + 0xfff000fffbafbafb) * 2^64 + 0xafbafbafbafbafba) * 2^64 + 0xfbafbafbafbafbaf)),
(BitVec.ofNat 312 ((((0xffffff000fffff * 2^64 + 0xffffffffff000fff) * 2^64 + 0xffffff000ef7ef7e) * 2^64 + 0xf7ef7ef7ef7ef7ef) * 2^64 + 0x7ef7ef7ef7ef7ef7)),
(BitVec.ofNat 312 ((((0xffffffffffffff * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff) * 2^64 + 0xffffffffffffffff))]
def bank (v : Array W) (ms : List Nat) := ms.map fun j => v[j]!
def posPts : Array (Fin 5 × Fin 5) := #[(0,0),(0,1),(1,2),(1,3),(2,0),(2,2),(2,4),(3,1),(3,2),(3,4),(4,0),(4,3),(4,4)]
def negPts : Array (Fin 5 × Fin 5) := #[(0,2),(0,3),(0,4),(1,0),(1,1),(1,4),(2,1),(2,3),(3,0),(3,3),(4,1),(4,2)]
def sample (i : Fin 312) : Fin 5 × Fin 5 :=
  if i.val < 156 then negPts[i.val % 12]! else posPts[(i.val-156)/12]!
abbrev Pt := Fin 5 × Fin 5
abbrev Wire := Set Pt
abbrev G := Wire × Wire × Bool
def init : Set Wire := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
    (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
def step (A : Set Wire) (g : G) : Set Wire := A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧
   z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def target : Wire := {p | (26957187 : Nat).testBit (5*p.1.val+p.2.val) = true}

def bitsOf {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem bitsOf_get {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (bitsOf f).getLsbD i.val = f i := by
  simp only [bitsOf, BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [i.isLt]
noncomputable def pack (w : Wire) : W := by classical exact bitsOf (fun i => decide (sample i ∈ w))

theorem packedOp (a b : Wire) (o : Bool) :
    pack (if o then a ∩ b else a ∪ b) = (if o then pack a &&& pack b else pack a ||| pack b) := by
  classical
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have read (w : Wire) : (pack w).getLsbD i = decide (sample ⟨i,hi⟩ ∈ w) := bitsOf_get _ ⟨i,hi⟩
  cases o <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_and,BitVec.getLsbD_or,read]
  · simp
  · simp

def isMember (m : Nat) (i : Fin 5) := m.testBit i.val
theorem rawRead (s : Bool) (m : Fin 32) (i : Fin 312) :
    ((if s then rowPin else colPin)[m.val]!).getLsbD i.val =
    isMember m.val (if s then (sample i).1 else (sample i).2) := by
  revert s m i
  decide +kernel
theorem memberIndex (a : Set (Fin 5)) : ∃ m : Fin 32, ∀ i : Fin 5, isMember m.val i = true ↔ i ∈ a := by
  classical
  let t := bitsOf (fun i : Fin 5 => decide (i ∈ a))
  refine ⟨t.toFin,?_⟩
  intro i
  have eq := bitsOf_get (fun j : Fin 5 => decide (j ∈ a)) i
  change t.getLsbD i.val = true ↔ _
  rw [show t.getLsbD i.val = decide (i ∈ a) from eq]
  exact decide_eq_true_iff

def rowIds : List Nat := List.range 32
def colIds : List Nat := (List.range 32).filter (fun i => i != 0 && i != 31)
def seedStock : List W := bank rowPin rowIds ++ bank colPin colIds
theorem universe_nd : seedStock.Nodup := by decide +kernel
theorem allSeeds : ∀ (s : Bool) (m : Fin 32),
    (if s then rowPin else colPin)[m.val]! ∈ seedStock := by decide +kernel
theorem free_mem (s : Wire) (hs : s ∈ init) : pack s ∈ seedStock := by
  classical
  rcases hs with ⟨a,rfl⟩ | ⟨a,rfl⟩
  all_goals obtain ⟨m,hm⟩ := memberIndex a
  · suffices e : pack {p | p.1 ∈ a} = rowPin[m.val]! by rw [e]; exact allSeeds true m
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [show (rowPin[m.val]!).getLsbD i = isMember m.val (sample ⟨i,h⟩).1 from rawRead true m ⟨i,h⟩]
    rw [show (pack {p | p.1 ∈ a}).getLsbD i = decide ((sample ⟨i,h⟩).1 ∈ a) from bitsOf_get _ ⟨i,h⟩]
    by_cases hh : (sample ⟨i,h⟩).1 ∈ a
    · simp [hh,(hm _).mpr hh]
    · have hn : isMember m.val (sample ⟨i,h⟩).1 = false := by cases he : isMember m.val (sample ⟨i,h⟩).1 <;> simp_all [hm]
      simp [hh,hn]
  · suffices e : pack {p | p.2 ∈ a} = colPin[m.val]! by rw [e]; exact allSeeds false m
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [show (colPin[m.val]!).getLsbD i = isMember m.val (sample ⟨i,h⟩).2 from rawRead false m ⟨i,h⟩]
    rw [show (pack {p | p.2 ∈ a}).getLsbD i = decide ((sample ⟨i,h⟩).2 ∈ a) from bitsOf_get _ ⟨i,h⟩]
    by_cases hh : (sample ⟨i,h⟩).2 ∈ a
    · simp [hh,(hm _).mpr hh]
    · have hn : isMember m.val (sample ⟨i,h⟩).2 = false := by cases he : isMember m.val (sample ⟨i,h⟩).2 <;> simp_all [hm]
      simp [hh,hn]

theorem decideFromBit {p : Prop} [Decidable p] (b : Bool) (h : p ↔ b = true) : decide p = b := by
  cases b with
  | false =>
    have no : ¬p := by intro hp; exact Bool.noConfusion (h.mp hp)
    simp [no]
  | true => exact decide_eq_true (h.mpr rfl)

theorem packedGoal : pack target = goal := by
  classical
  have finite : ∀ i : Fin 312, goal.getLsbD i.val = (26957187 : Nat).testBit (5*(sample i).1.val+(sample i).2.val) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show goal.getLsbD i = _ from finite ⟨i,hi⟩]
  rw [show (pack target).getLsbD i = decide (sample ⟨i,hi⟩ ∈ target) from bitsOf_get _ ⟨i,hi⟩]
  have hs : sample ⟨i,hi⟩ ∈ target ↔ (26957187 : Nat).testBit (5*(sample ⟨i,hi⟩).1.val+(sample ⟨i,hi⟩).2.val) = true := Iff.rfl
  exact decideFromBit _ hs

theorem physical (gs : List G) (A : Set Wire) (av : Finset W)
    (cover : ∀ w ∈ A, pack w ∈ av) (h : target ∈ gs.foldl step A) : build basicOps goal gs.length av := by
  classical
  induction gs generalizing A av with
  | nil => rw [← packedGoal]; exact cover _ h
  | cons g gs ih =>
    rcases g with ⟨a,b,o⟩
    let z := if o then a ∩ b else a ∪ b
    by_cases ready : a ∈ A ∧ b ∈ A
    · have ha := cover a ready.1
      have hb := cover b ready.2
      have op : pack z ∈ basicOps (pack a) (pack b) := by
        rw [show pack z = _ from packedOp a b o]
        cases o <;> simp [basicOps,ops]
      by_cases present : pack z ∈ av
      · apply Or.inl
        apply ih (step A (a,b,o)) av _ h
        rintro w (hw | ⟨_,_,rfl⟩)
        · exact cover _ hw
        · exact present
      · have neq : pack a ≠ pack b := by
          intro eq
          apply present
          rw [show pack z = _ from packedOp a b o, eq]
          cases o <;> simpa using hb
        refine Or.inr ⟨_,ha,_,hb,neq,_,op,ih (step A (a,b,o)) (insert (pack z) av) ?_ h⟩
        rintro w (hw | ⟨_,_,rfl⟩)
        · exact Finset.mem_insert_of_mem (cover _ hw)
        · exact Finset.mem_insert_self _ _
    · apply Or.inl
      apply ih (step A (a,b,o)) av _ h
      rintro w (hw | ⟨aa,bb,_⟩)
      · exact cover _ hw
      · exact (ready ⟨aa,bb⟩).elim

def combos : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], _+1 => []
  | a::as, n => combos as n ++ (match n with
    | 0 => []
    | m+1 => (combos as m).map (a :: ·))
theorem filter_combo (xs : List Nat) (p : Nat → Bool) :
    xs.filter p ∈ combos xs (xs.filter p).length := by
  induction xs with
  | nil => simp [combos]
  | cons x xs ih =>
    cases h : p x
    · simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,combos]
      exact List.mem_append_left _ ih
    · simp only [List.filter_cons,h,ite_true,List.length_cons,combos]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def pen (r : Bool) := if r then rowPin else colPin
def ids (r : Bool) := if r then rowIds else colIds
def sideOK (r : Bool) (s : List Nat) : Bool :=
  (cuts (bank (pen r) s) ||| cuts (bank (pen (!r)) (ids (!r)))) == -1
def valid (r : Bool) (n : Nat) : List (List Nat) :=
  (combos (ids r) n).filter (sideOK r)
def checkedPair (r c : List Nat) : Bool :=
  let ws := bank rowPin r ++ bank colPin c
  !optimized 8 (9-ws.length) ws
def checkedAll (r c : Nat) : Bool := (valid true r).all fun a => (valid false c).all (checkedPair a)

theorem cutAppend (a b : List W) : cuts (a++b) = cuts a ||| cuts b := by
  induction a with
  | nil => simp [cuts]
  | cons w ws ih =>
    change (sep w ||| cuts (ws++b)) = (sep w ||| cuts ws) ||| cuts b
    rw [ih,BitVec.or_assoc]

theorem extendFull {ys zs : List W} (ss : ys ⊆ zs) (full : cuts ys = -1) : cuts zs = -1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have on : (-1 : BitVec 156).getLsbD j = true := by
    change (BitVec.allOnes 156).getLsbD j = true
    rw [BitVec.getLsbD_eq_getElem hj,BitVec.getElem_allOnes]
  have hit : (cuts ys).getLsbD j = true := by rw [full]; exact on
  obtain ⟨w,hw,d⟩ := (cuts_spec ys ⟨j,hj⟩).mp hit
  have yes := (cuts_spec zs ⟨j,hj⟩).mpr ⟨w,ss hw,d⟩
  exact yes.trans on.symm

theorem bank_filter (a : Array W) (ls : List Nat) (S : Finset W) :
    bank a (ls.filter (fun j => decide (a[j]! ∈ S))) = (bank a ls).filter (fun w => decide (w ∈ S)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : a[x]! ∈ S <;> simp_all [bank]

def row4 : List (List Nat) := [
[11, 12, 18, 21],
[11, 12, 17, 22],
[10, 13, 19, 20],
[10, 13, 17, 22],
[9, 14, 19, 20],
[9, 14, 18, 21],
[7, 12, 18, 25],
[7, 12, 17, 26],
[7, 10, 20, 25],
[7, 10, 17, 28],
[7, 9, 20, 26],
[7, 9, 18, 28],
[6, 13, 19, 24],
[6, 13, 17, 26],
[6, 11, 21, 24],
[6, 11, 17, 28],
[6, 9, 21, 26],
[6, 9, 19, 28],
[5, 14, 19, 24],
[5, 14, 18, 25],
[5, 11, 22, 24],
[5, 11, 18, 28],
[5, 10, 22, 25],
[5, 10, 19, 28],
[3, 14, 21, 24],
[3, 14, 20, 25],
[3, 13, 22, 24],
[3, 13, 20, 26],
[3, 12, 22, 25],
[3, 12, 21, 26]]
def col4 : List (List Nat) := [
[11, 12, 18, 21],
[11, 12, 17, 22],
[10, 13, 19, 20],
[10, 13, 17, 22],
[9, 14, 19, 20],
[9, 14, 18, 21],
[7, 12, 18, 25],
[7, 12, 17, 26],
[7, 10, 20, 25],
[7, 10, 17, 28],
[7, 9, 20, 26],
[7, 9, 18, 28],
[6, 13, 19, 24],
[6, 13, 17, 26],
[6, 11, 21, 24],
[6, 11, 17, 28],
[6, 9, 21, 26],
[6, 9, 19, 28],
[5, 14, 19, 24],
[5, 14, 18, 25],
[5, 11, 22, 24],
[5, 11, 18, 28],
[5, 10, 22, 25],
[5, 10, 19, 28],
[3, 14, 21, 24],
[3, 14, 20, 25],
[3, 13, 22, 24],
[3, 13, 20, 26],
[3, 12, 22, 25],
[3, 12, 21, 26]]
class RootFloors : Prop where
  rowFour : valid true 4 = row4
  colFour : valid false 4 = col4
  tiny : ∀ (b : Bool) (k : Fin 4), valid b k.val = []
  stock : checkedAll 4 4 = true
end PEqualNP.Outside.L_meta_69753.Packed
namespace PEqualNP.Outside.L_meta_69753.Spectrum
def fixed : Array Nat := #[3, 12, 21, 26]
def merge (o : Bool) (x y : Nat) := if o then x &&& y else x ||| y
inductive Form : Nat → Nat → (Fin 5 → Nat) → Prop
  | row (i : Fin 4) : Form (2^i.val) 0 (fun _ => fixed[i.val]!)
  | col (b : Fin 5 → Bool) : Form 0 1 (fun j => if b j then 31 else 0)
  | node {l c r d x y} (o : Bool) (disj : l &&& r = 0) (a : Form l c x) (b : Form r d y) :
      Form (l ||| r) (c+d) (fun j => merge o (x j) (y j))
def bad : List (List Nat) := [
[3, 12, 21, 22, 25],
[3, 12, 21, 22, 26],
[3, 12, 21, 25, 26],
[3, 12, 22, 25, 26],
[3, 13, 14, 20, 25],
[3, 13, 14, 20, 26],
[3, 13, 14, 21, 24],
[3, 13, 14, 22, 24],
[3, 13, 20, 25, 26],
[3, 13, 21, 22, 24],
[3, 14, 20, 25, 26],
[3, 14, 21, 22, 24],
[5, 10, 19, 22, 25],
[5, 10, 19, 22, 28],
[5, 10, 19, 25, 28],
[5, 10, 22, 25, 28],
[5, 11, 14, 18, 25],
[5, 11, 14, 18, 28],
[5, 11, 14, 19, 24],
[5, 11, 14, 22, 24],
[5, 11, 18, 25, 28],
[5, 11, 19, 22, 24],
[5, 14, 18, 25, 28],
[5, 14, 19, 22, 24],
[6, 9, 19, 21, 26],
[6, 9, 19, 21, 28],
[6, 9, 19, 26, 28],
[6, 9, 21, 26, 28],
[6, 11, 13, 17, 26],
[6, 11, 13, 17, 28],
[6, 11, 13, 19, 24],
[6, 11, 13, 21, 24],
[6, 11, 17, 26, 28],
[6, 11, 19, 21, 24],
[6, 13, 17, 26, 28],
[6, 13, 19, 21, 24],
[7, 9, 14, 18, 21],
[7, 9, 14, 18, 28],
[7, 9, 14, 19, 20],
[7, 9, 14, 20, 26],
[7, 9, 18, 21, 28],
[7, 9, 19, 20, 26],
[7, 10, 13, 17, 22],
[7, 10, 13, 17, 28],
[7, 10, 13, 19, 20],
[7, 10, 13, 20, 25],
[7, 10, 17, 22, 28],
[7, 10, 19, 20, 25],
[7, 11, 12, 17, 22],
[7, 11, 12, 17, 26],
[7, 11, 12, 18, 21],
[7, 11, 12, 18, 25],
[7, 12, 17, 22, 26],
[7, 12, 18, 21, 25],
[9, 14, 18, 21, 28],
[9, 14, 19, 20, 26],
[10, 13, 17, 22, 28],
[10, 13, 19, 20, 25],
[11, 12, 17, 22, 26],
[11, 12, 18, 21, 25]]

end PEqualNP.Outside.L_meta_69753.Spectrum
namespace PEqualNP.Outside.L_meta_69753.Lower.Tree
open PEqualNP.Outside.L_meta_69753.Spectrum
open PEqualNP.Outside.L_meta_69753.Packed (live)
def code (s : Finset (Fin 4)) : Nat := s.sum (fun i => 2^i.val)
class SharedBranch : Prop where
  branch {α : Type} [DecidableEq α] (f : Bool → α → α → α) (target : α) (s C : Finset α)
      (run : live (fun a b => {f false a b,f true a b}) target 8 s) (mass : s.card = 9)
      (label : α → Option (Fin 4)) (keys : Fin 4 → α)
      (keyEq : ∀ x i, label x = some i ↔ x = keys i) (keyMem : ∀ i, keys i ∈ s)
      (part : ∀ w ∈ s, label w = none ↔ w ∈ C) (Csub : C ⊆ s) (Ccard : C.card = 5)
      (obs : α → Fin 5 → Nat) (hom : ∀ o a b j, obs (f o a b) j = merge o (obs a j) (obs b j))
      (atomForm : ∀ w ∈ s, Form (code ((label w).toFinset)) (if (label w).isSome then 0 else 1) (obs w))
      (badRows : ∃ g ∈ bad, ∀ v ∈ g, ∃ j, obs target j = v) : False
end PEqualNP.Outside.L_meta_69753.Lower.Tree
namespace PEqualNP.Outside.L_meta_69753.Packed
structure Chart where
  dir : Bool
  ids : List Nat
  points : Array (Fin 5)
  labels : Array Nat
  deriving Inhabited
def charts : List Chart := [
⟨true,[3, 12, 21, 26],#[0, 1, 2, 3, 4],#[3, 12, 21, 26]⟩,
⟨true,[3, 12, 22, 25],#[0, 1, 3, 2, 4],#[3, 12, 25, 22]⟩,
⟨true,[3, 13, 20, 26],#[0, 1, 2, 4, 3],#[3, 20, 13, 26]⟩,
⟨true,[3, 13, 22, 24],#[0, 1, 3, 4, 2],#[3, 24, 13, 22]⟩,
⟨true,[3, 14, 20, 25],#[0, 1, 4, 2, 3],#[3, 20, 25, 14]⟩,
⟨true,[3, 14, 21, 24],#[0, 1, 4, 3, 2],#[3, 24, 21, 14]⟩,
⟨true,[5, 10, 19, 28],#[0, 2, 1, 3, 4],#[5, 10, 19, 28]⟩,
⟨true,[5, 10, 22, 25],#[0, 2, 3, 1, 4],#[5, 10, 25, 22]⟩,
⟨true,[5, 11, 18, 28],#[0, 2, 1, 4, 3],#[5, 18, 11, 28]⟩,
⟨true,[5, 11, 22, 24],#[0, 2, 3, 4, 1],#[5, 24, 11, 22]⟩,
⟨true,[5, 14, 18, 25],#[0, 2, 4, 1, 3],#[5, 18, 25, 14]⟩,
⟨true,[5, 14, 19, 24],#[0, 2, 4, 3, 1],#[5, 24, 19, 14]⟩,
⟨true,[6, 9, 19, 28],#[0, 3, 1, 2, 4],#[9, 6, 19, 28]⟩,
⟨true,[6, 9, 21, 26],#[0, 3, 2, 1, 4],#[9, 6, 21, 26]⟩,
⟨true,[6, 11, 17, 28],#[0, 4, 1, 2, 3],#[17, 6, 11, 28]⟩,
⟨true,[6, 11, 21, 24],#[1, 2, 3, 4, 0],#[6, 24, 11, 21]⟩,
⟨true,[6, 13, 17, 26],#[0, 4, 2, 1, 3],#[17, 6, 13, 26]⟩,
⟨true,[6, 13, 19, 24],#[1, 2, 4, 3, 0],#[6, 24, 19, 13]⟩,
⟨true,[7, 9, 18, 28],#[0, 3, 1, 4, 2],#[9, 18, 7, 28]⟩,
⟨true,[7, 9, 20, 26],#[0, 3, 2, 4, 1],#[9, 20, 7, 26]⟩,
⟨true,[7, 10, 17, 28],#[0, 4, 1, 3, 2],#[17, 10, 7, 28]⟩,
⟨true,[7, 10, 20, 25],#[1, 3, 2, 4, 0],#[10, 20, 7, 25]⟩,
⟨true,[7, 12, 17, 26],#[0, 4, 2, 3, 1],#[17, 12, 7, 26]⟩,
⟨true,[7, 12, 18, 25],#[1, 4, 2, 3, 0],#[18, 12, 7, 25]⟩,
⟨true,[9, 14, 18, 21],#[0, 3, 4, 1, 2],#[9, 18, 21, 14]⟩,
⟨true,[9, 14, 19, 20],#[0, 3, 4, 2, 1],#[9, 20, 19, 14]⟩,
⟨true,[10, 13, 17, 22],#[0, 4, 3, 1, 2],#[17, 10, 13, 22]⟩,
⟨true,[10, 13, 19, 20],#[1, 3, 4, 2, 0],#[10, 20, 19, 13]⟩,
⟨true,[11, 12, 17, 22],#[0, 4, 3, 2, 1],#[17, 12, 11, 22]⟩,
⟨true,[11, 12, 18, 21],#[1, 4, 3, 2, 0],#[18, 12, 11, 21]⟩,
⟨false,[3, 12, 21, 26],#[0, 1, 2, 3, 4],#[3, 12, 21, 26]⟩,
⟨false,[3, 12, 22, 25],#[0, 1, 3, 2, 4],#[3, 12, 25, 22]⟩,
⟨false,[3, 13, 20, 26],#[0, 1, 2, 4, 3],#[3, 20, 13, 26]⟩,
⟨false,[3, 13, 22, 24],#[0, 1, 3, 4, 2],#[3, 24, 13, 22]⟩,
⟨false,[3, 14, 20, 25],#[0, 1, 4, 2, 3],#[3, 20, 25, 14]⟩,
⟨false,[3, 14, 21, 24],#[0, 1, 4, 3, 2],#[3, 24, 21, 14]⟩,
⟨false,[5, 10, 19, 28],#[0, 2, 1, 3, 4],#[5, 10, 19, 28]⟩,
⟨false,[5, 10, 22, 25],#[0, 2, 3, 1, 4],#[5, 10, 25, 22]⟩,
⟨false,[5, 11, 18, 28],#[0, 2, 1, 4, 3],#[5, 18, 11, 28]⟩,
⟨false,[5, 11, 22, 24],#[0, 2, 3, 4, 1],#[5, 24, 11, 22]⟩,
⟨false,[5, 14, 18, 25],#[0, 2, 4, 1, 3],#[5, 18, 25, 14]⟩,
⟨false,[5, 14, 19, 24],#[0, 2, 4, 3, 1],#[5, 24, 19, 14]⟩,
⟨false,[6, 9, 19, 28],#[0, 3, 1, 2, 4],#[9, 6, 19, 28]⟩,
⟨false,[6, 9, 21, 26],#[0, 3, 2, 1, 4],#[9, 6, 21, 26]⟩,
⟨false,[6, 11, 17, 28],#[0, 4, 1, 2, 3],#[17, 6, 11, 28]⟩,
⟨false,[6, 11, 21, 24],#[1, 2, 3, 4, 0],#[6, 24, 11, 21]⟩,
⟨false,[6, 13, 17, 26],#[0, 4, 2, 1, 3],#[17, 6, 13, 26]⟩,
⟨false,[6, 13, 19, 24],#[1, 2, 4, 3, 0],#[6, 24, 19, 13]⟩,
⟨false,[7, 9, 18, 28],#[0, 3, 1, 4, 2],#[9, 18, 7, 28]⟩,
⟨false,[7, 9, 20, 26],#[0, 3, 2, 4, 1],#[9, 20, 7, 26]⟩,
⟨false,[7, 10, 17, 28],#[0, 4, 1, 3, 2],#[17, 10, 7, 28]⟩,
⟨false,[7, 10, 20, 25],#[1, 3, 2, 4, 0],#[10, 20, 7, 25]⟩,
⟨false,[7, 12, 17, 26],#[0, 4, 2, 3, 1],#[17, 12, 7, 26]⟩,
⟨false,[7, 12, 18, 25],#[1, 4, 2, 3, 0],#[18, 12, 7, 25]⟩,
⟨false,[9, 14, 18, 21],#[0, 3, 4, 1, 2],#[9, 18, 21, 14]⟩,
⟨false,[9, 14, 19, 20],#[0, 3, 4, 2, 1],#[9, 20, 19, 14]⟩,
⟨false,[10, 13, 17, 22],#[0, 4, 3, 1, 2],#[17, 10, 13, 22]⟩,
⟨false,[10, 13, 19, 20],#[1, 3, 4, 2, 0],#[10, 20, 19, 13]⟩,
⟨false,[11, 12, 17, 22],#[0, 4, 3, 2, 1],#[17, 12, 11, 22]⟩,
⟨false,[11, 12, 18, 21],#[1, 4, 3, 2, 0],#[18, 12, 11, 21]⟩]
def cellIndex : Array Nat := #[156, 168, 0, 1, 2, 3, 4, 180, 192, 5, 204, 6, 216, 7, 228, 8, 240, 252, 9, 264, 276, 10, 11, 288, 300]

def key (q : Chart) (i : Fin 4) : W :=
  (if q.dir then rowPin else colPin)[q.labels[i.val]!]!
def opposite (q : Chart) (m : Fin 32) : W := (if q.dir then colPin else rowPin)[m.val]!
def ix (q : Chart) (i j : Fin 5) : Nat :=
  let t := q.points[i.val]!
  cellIndex[(if q.dir then 5*t.val+j.val else 5*j.val+t.val)]!
def readCell (q : Chart) (w : W) (j : Fin 5) : Nat :=
  (bitsOf (fun i => w.getLsbD (ix q i j))).toNat
def combine (o : Bool) (a b : Nat) := if o then a &&& b else a ||| b
theorem bitsAnd {n : Nat} (f g : Fin n → Bool) : bitsOf (fun i => f i && g i) = bitsOf f &&& bitsOf g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (bitsOf_get _ ⟨i,hi⟩).trans (by rw [BitVec.getLsbD_and,bitsOf_get f ⟨i,hi⟩,bitsOf_get g ⟨i,hi⟩])
theorem bitsOr {n : Nat} (f g : Fin n → Bool) : bitsOf (fun i => f i || g i) = bitsOf f ||| bitsOf g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (bitsOf_get _ ⟨i,hi⟩).trans (by rw [BitVec.getLsbD_or,bitsOf_get f ⟨i,hi⟩,bitsOf_get g ⟨i,hi⟩])
theorem readStep (q : Chart) (a b : W) (o : Bool) (j : Fin 5) :
    readCell q (if o then a &&& b else a ||| b) j = combine o (readCell q a j) (readCell q b j) := by
  cases o
  · simp only [Bool.false_eq_true,ite_false,combine,readCell,BitVec.getLsbD_or,bitsOr]
    rfl
  · simp only [ite_true,combine,readCell,BitVec.getLsbD_and,bitsAnd]
    rfl
def targetRows : List (List Nat) := [
[3, 12, 21, 22, 25],
[3, 12, 21, 22, 26],
[3, 12, 21, 25, 26],
[3, 12, 22, 25, 26],
[3, 13, 14, 20, 25],
[3, 13, 14, 20, 26],
[3, 13, 14, 21, 24],
[3, 13, 14, 22, 24],
[3, 13, 20, 25, 26],
[3, 13, 21, 22, 24],
[3, 14, 20, 25, 26],
[3, 14, 21, 22, 24],
[5, 10, 19, 22, 25],
[5, 10, 19, 22, 28],
[5, 10, 19, 25, 28],
[5, 10, 22, 25, 28],
[5, 11, 14, 18, 25],
[5, 11, 14, 18, 28],
[5, 11, 14, 19, 24],
[5, 11, 14, 22, 24],
[5, 11, 18, 25, 28],
[5, 11, 19, 22, 24],
[5, 14, 18, 25, 28],
[5, 14, 19, 22, 24],
[6, 9, 19, 21, 26],
[6, 9, 19, 21, 28],
[6, 9, 19, 26, 28],
[6, 9, 21, 26, 28],
[6, 11, 13, 17, 26],
[6, 11, 13, 17, 28],
[6, 11, 13, 19, 24],
[6, 11, 13, 21, 24],
[6, 11, 17, 26, 28],
[6, 11, 19, 21, 24],
[6, 13, 17, 26, 28],
[6, 13, 19, 21, 24],
[7, 9, 14, 18, 21],
[7, 9, 14, 18, 28],
[7, 9, 14, 19, 20],
[7, 9, 14, 20, 26],
[7, 9, 18, 21, 28],
[7, 9, 19, 20, 26],
[7, 10, 13, 17, 22],
[7, 10, 13, 17, 28],
[7, 10, 13, 19, 20],
[7, 10, 13, 20, 25],
[7, 10, 17, 22, 28],
[7, 10, 19, 20, 25],
[7, 11, 12, 17, 22],
[7, 11, 12, 17, 26],
[7, 11, 12, 18, 21],
[7, 11, 12, 18, 25],
[7, 12, 17, 22, 26],
[7, 12, 18, 21, 25],
[9, 14, 18, 21, 28],
[9, 14, 19, 20, 26],
[10, 13, 17, 22, 28],
[10, 13, 19, 20, 25],
[11, 12, 17, 22, 26],
[11, 12, 18, 21, 25]]

def fixed : Array Nat := #[3, 12, 21, 26]
def banks4 : List (List Nat) := [[3, 12, 21, 26],[3, 12, 22, 25],[3, 13, 20, 26],[3, 13, 22, 24],[3, 14, 20, 25],[3, 14, 21, 24],[5, 10, 19, 28],[5, 10, 22, 25],[5, 11, 18, 28],[5, 11, 22, 24],[5, 14, 18, 25],[5, 14, 19, 24],[6, 9, 19, 28],[6, 9, 21, 26],[6, 11, 17, 28],[6, 11, 21, 24],[6, 13, 17, 26],[6, 13, 19, 24],[7, 9, 18, 28],[7, 9, 20, 26],[7, 10, 17, 28],[7, 10, 20, 25],[7, 12, 17, 26],[7, 12, 18, 25],[9, 14, 18, 21],[9, 14, 19, 20],[10, 13, 17, 22],[10, 13, 19, 20],[11, 12, 17, 22],[11, 12, 18, 21]]

def geo (q : Chart) : Bool :=
  (List.finRange 4).all (fun i =>
    (List.finRange 5).all (fun j => readCell q (key q i) j == fixed[i.val]!) &&
    (List.finRange 4).all (fun v => decide (v = i) == (key q v == key q i)) &&
    (List.finRange 32).all (fun m => opposite q m != key q i)) &&
  (List.finRange 32).all (fun m => (List.finRange 5).all (fun j =>
    let x := readCell q (opposite q m) j
    (x==0) || (x==31))) &&
  targetRows.any (fun ts => ts.all (fun t => (List.finRange 5).any (fun j => readCell q goal j == t)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chartsGood : charts.all geo = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chartsCover : ∀ dir : Bool, banks4.all (fun r => charts.any (fun q => q.dir == dir && q.ids == r)) = true := by decide +kernel

end PEqualNP.Outside.L_meta_69753.Packed
namespace PEqualNP.Outside.L_meta_69753.Packed
open PEqualNP.Outside.L_meta_69753.Lower.Tree
open PEqualNP.Outside.L_meta_69753.Spectrum

noncomputable def nameKey (q : Chart) (w : W) : Option (Fin 4) := by
  classical
  exact if h : ∃ i : Fin 4, w = key q i then some h.choose else none
theorem name_iff (q : Chart) (single : Function.Injective (key q)) (w : W) (i : Fin 4) :
    nameKey q w = some i ↔ w = key q i := by
  classical
  unfold nameKey
  split
  next h =>
    have hk := h.choose_spec
    simp only [Option.some.injEq]
    exact ⟨fun eq => by simpa [eq] using hk,fun eq => single (hk.symm.trans eq)⟩
  next h =>
    constructor
    · intro e; cases e
    · intro e; exact (h ⟨i,e⟩).elim

theorem info (q : Chart) (ok : geo q = true) :
    (∀ i j, readCell q (key q i) j = Packed.fixed[i.val]!) ∧ Function.Injective (key q) ∧
    (∀ m i, opposite q m ≠ key q i) ∧
    (∀ m j, readCell q (opposite q m) j = 0 ∨ readCell q (opposite q m) j = 31) ∧
    ∃ g ∈ Spectrum.bad, ∀ v ∈ g, ∃ j, readCell q goal j = v := by
  simp only [geo,List.all_eq_true,Bool.and_eq_true,List.any_eq_true,Bool.or_eq_true,
              List.mem_finRange,forall_const,exists_true_left,true_implies, true_and,
              beq_iff_eq,bne_iff_ne] at ok
  rcases ok with ⟨⟨A,B⟩,H⟩
  refine ⟨fun i => (A i).1.1,?_,fun m i => (A i).2 m,B,H⟩
  intro i j eq
  have p := (A j).1.2 i
  exact of_decide_eq_true (p.trans (beq_iff_eq.mpr eq))

theorem keySetsCheck : charts.all (fun q => decide
    ((bank (pen q.dir) q.ids).toFinset = Finset.univ.image (key q))) = true := by decide +kernel

theorem normalized [SharedBranch] (q : Chart) (member : q ∈ charts) (s C : Finset W)
    (hstock : s = Finset.univ.image (key q) ∪ C)
    (opps : ∀ w ∈ C, ∃ m, w = opposite q m)
    (csz : C.card = 5) (size : s.card = 9) (run : live basicOps goal 8 s) : False := by
  classical
  obtain ⟨small,inject,apart,colObs,goalObs⟩ := info q (List.all_eq_true.mp chartsGood q member)
  let f := fun (o : Bool) (a b : W) => if o then a &&& b else a ||| b
  have opsEq : basicOps = fun a b => ({f false a b,f true a b} : Finset W) := by
    funext a b; ext w; simp [basicOps,ops,f,or_comm]
  rw [opsEq] at run
  have inc : C ⊆ s := hstock ▸ Finset.subset_union_right
  have isNone (w : W) (hw : w ∈ s) : nameKey q w = none ↔ w ∈ C := by
    constructor
    · intro hn
      rw [hstock] at hw
      rcases Finset.mem_union.mp hw with inkey|done
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inkey
        have e := (name_iff q inject _ i).mpr rfl
        simp [hn] at e
      · exact done
    · intro hc
      obtain ⟨m,rfl⟩ := opps w hc
      cases h : nameKey q (opposite q m) with
      | none => rfl
      | some i => exact (apart m i ((name_iff q inject _ i).mp h)).elim
  apply SharedBranch.branch f goal s C run size (nameKey q) (key q) (name_iff q inject)
    (fun i => hstock ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    isNone inc csz (readCell q) (fun o a b j => readStep q a b o j) _ goalObs
  intro w hw
  cases hn : nameKey q w with
  | none =>
    obtain ⟨m,rfl⟩ := opps w ((isNone _ hw).mp hn)
    let b := fun j => decide (readCell q (opposite q m) j = 31)
    have eq : (fun j => if b j then 31 else 0) = readCell q (opposite q m) := by
      funext j
      rcases colObs m j with e|e <;> simp [b,e]
    simpa [Lower.Tree.code,eq] using Form.col b
  | some i =>
    obtain rfl := (name_iff q inject _ i).mp hn
    have e : (fun _ : Fin 5 => Spectrum.fixed[i.val]!) = readCell q (key q i) := by
      funext j; exact (small i j).symm
    simpa [Lower.Tree.code,e] using Form.row i
end PEqualNP.Outside.L_meta_69753.Packed
namespace PEqualNP.Outside.L_meta_69753.Packed
theorem largeCase [Lower.Tree.SharedBranch] (dir : Bool) (r c : List Nat) (r4 : r ∈ banks4)
    (smallC : ∀ m ∈ c, m < 32) (len : c.length = 5)
    (unique : (bank (pen (!dir)) c).Nodup)
    (s : Finset W) (sz : s.card = 9)
    (eq : s = (bank (pen dir) r ++ bank (pen (!dir)) c).toFinset) (run : live basicOps goal 8 s) : False := by
  obtain ⟨q,hq,H⟩ := List.any_eq_true.mp (List.all_eq_true.mp (chartsCover dir) r r4)
  obtain ⟨eqDir,eqIds⟩ : q.dir = dir ∧ q.ids = r := by simpa using H
  have ready : (bank (pen q.dir) q.ids).toFinset = Finset.univ.image (key q) :=
    of_decide_eq_true (List.all_eq_true.mp keySetsCheck q hq)
  rw [eqDir,eqIds] at ready
  apply normalized q hq s (bank (pen (!dir)) c).toFinset _ _ _ sz run
  · rw [eq,List.toFinset_append,ready]
  · intro w hw
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    refine ⟨⟨m,smallC m hm⟩,?_⟩
    cases hd : q.dir <;> simp_all [opposite,pen]
  · rw [List.toFinset_card_of_nodup unique]
    simpa [bank] using len

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rowFourIn : row4.all (fun t => t ∈ banks4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem colFourIn : col4.all (fun t => t ∈ banks4) = true := by decide +kernel
theorem extendN {m n : Nat} {s : Finset W} (mn : m ≤ n) (h : live basicOps goal m s) : live basicOps goal n s := by
  induction mn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem finish [RootFloors] [Lower.Tree.SharedBranch]
    (gs : List G) (hs : gs.length ≤ 8) (hg : target ∈ gs.foldl step init) : False := by
  have run := physical gs init seedStock.toFinset (fun w h => List.mem_toFinset.mpr (free_mem w h)) hg
  obtain ⟨s,ss,hl⟩ := compress run
  have hl8 : live basicOps goal 8 s := extendN hs hl
  let r := rowIds.filter (fun j => decide (rowPin[j]! ∈ s))
  let c := colIds.filter (fun j => decide (colPin[j]! ∈ s))
  let ws := bank rowPin r ++ bank colPin c
  have eq : ws = seedStock.filter (fun w => decide (w∈s)) := by
    rw [show ws = bank rowPin r ++ bank colPin c from rfl,seedStock,List.filter_append,←bank_filter,←bank_filter]
  have nd : ws.Nodup := eq ▸ universe_nd.filter _
  have fin : ws.toFinset = s := by
    ext w
    rw [eq]
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact (·.2)
    · intro h; exact ⟨List.mem_toFinset.mp (ss h),h⟩
  have liveWs : live basicOps goal 8 ws.toFinset := fin ▸ hl8
  have sz := live_card liveWs
  rw [List.toFinset_card_of_nodup nd] at sz
  have lens : ws.length = r.length + c.length := by simp [ws,bank]
  have rIn : r ∈ valid true r.length := by
    apply List.mem_filter.mpr
    refine ⟨filter_combo _ _,?_⟩
    change (cuts (bank rowPin r) ||| cuts (bank colPin colIds) == -1) = true
    rw [←cutAppend,beq_iff_eq]
    apply extendFull (ys:=ws) _ (cuts_full liveWs)
    intro w hw
    rcases List.mem_append.mp (show w ∈ bank rowPin r ++ bank colPin c from hw) with hr|hc
    · exact List.mem_append_left _ hr
    · apply List.mem_append_right
      rw [show bank colPin c = _ from bank_filter colPin colIds s] at hc
      exact (List.mem_filter.mp hc).1
  have cIn : c ∈ valid false c.length := by
    apply List.mem_filter.mpr
    refine ⟨filter_combo _ _,?_⟩
    change (cuts (bank colPin c) ||| cuts (bank rowPin rowIds) == -1) = true
    rw [←cutAppend,beq_iff_eq]
    apply extendFull (ys:=ws) _ (cuts_full liveWs)
    intro w hw
    rcases List.mem_append.mp (show w ∈ bank rowPin r ++ bank colPin c from hw) with hr|hc
    · apply List.mem_append_right
      rw [show bank rowPin r = _ from bank_filter rowPin rowIds s] at hr
      exact (List.mem_filter.mp hr).1
    · exact List.mem_append_left _ hc
  have rmin : 4 ≤ r.length := by
    by_contra! h
    rw [RootFloors.tiny true ⟨r.length,h⟩] at rIn
    exact List.not_mem_nil rIn
  have cmin : 4 ≤ c.length := by
    by_contra! h
    rw [RootFloors.tiny false ⟨c.length,h⟩] at cIn
    exact List.not_mem_nil cIn

  have nodeCard : s.card = ws.length := by rw [←fin,List.toFinset_card_of_nodup nd]
  have rBound (m) (h : m ∈ r) : m < 32 := List.mem_range.mp (List.mem_filter.mp h).1
  have cBound (m) (h : m ∈ c) : m < 32 := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1
  obtain ⟨rnd,cnd,_⟩ := (List.nodup_append.mp (show (bank rowPin r ++ bank colPin c).Nodup from nd))
  have casesR : (r.length=4 ∧ c.length=4) ∨ (r.length=4 ∧ c.length=5) ∨ (r.length=5 ∧ c.length=4) := by omega
  rcases casesR with h|h|h
  · have ok : checkedAll r.length c.length = true := by simpa [h.1,h.2] using RootFloors.stock
    have stop := List.all_eq_true.mp (List.all_eq_true.mp ok r rIn) c cIn
    have yes := optimized_complete 8 ws (9-ws.length) nd (by omega) liveWs
    change (!optimized 8 (9-ws.length) ws) = true at stop
    simp [yes] at stop
  · rw [h.1,RootFloors.rowFour] at rIn
    have sm : r ∈ banks4 := of_decide_eq_true (List.all_eq_true.mp rowFourIn r rIn)
    exact largeCase true r c sm cBound h.2 cnd s (by omega) fin.symm hl8
  · rw [h.2,RootFloors.colFour] at cIn
    have sm : c ∈ banks4 := of_decide_eq_true (List.all_eq_true.mp colFourIn c cIn)
    apply largeCase false c r sm rBound h.1 rnd s (by omega) _ hl8
    rw [←fin]
    change (bank rowPin r ++ bank colPin c).toFinset = (bank colPin c ++ bank rowPin r).toFinset
    simp [Finset.union_comm]
end PEqualNP.Outside.L_meta_69753.Packed
