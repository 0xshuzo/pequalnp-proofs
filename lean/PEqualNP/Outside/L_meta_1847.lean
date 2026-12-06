import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_1847

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) :=
  rfl

lemma run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih => rw [run_cons, ih]; simp; omega

lemma run_getD (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (run gs x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih _ (by simp; omega), List.getD_append _ _ _ _ hw]

lemma run_split (gs : List Gate) (x : List Bool) (j : ℕ) :
    run gs x = run (gs.drop j) (run (gs.take j) x) := by
  simpa only [run, List.foldl_append] using
    congrArg (fun l : List Gate => run l x) (List.take_append_drop j gs).symm

def value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

lemma input_value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (p : Fin n) :
    value C x p = x p := by
  change (run C.gates (List.ofFn x)).getD p false = x p
  have hp : (p : ℕ) < (List.ofFn x).length := by simp
  rw [run_getD _ _ _ hp, List.getD_eq_getElem _ _ hp]
  simp

lemma missing_value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ)
    (hw : n + C.size ≤ w) : value C x w = false := by
  change (run C.gates (List.ofFn x)).getD w false = false
  exact List.getD_eq_default _ _ (by simpa [run_length, Circuit.size] using hw)

lemma gate_value {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ)
    (hn : n ≤ w) (hw : w < n + C.size) :
    let g := C.gates[w - n]'(by unfold Circuit.size at hw; omega)
    value C x w = g.op.eval (g.inputs.map fun r => if r < w then value C x r else false) := by
  let j := w - n
  have hj : j < C.gates.length := by unfold j Circuit.size at *; omega
  let g := C.gates[j]
  let earlier := run (C.gates.take j) (List.ofFn x)
  have plen : earlier.length = w := by
    simp [earlier, run_length, Nat.min_eq_left hj.le, j]; omega
  have split : run C.gates (List.ofFn x) = run (g :: C.gates.drop (j + 1)) earlier := by
    rw [run_split C.gates (List.ofFn x) j, List.drop_eq_getElem_cons hj]
  have read (r : ℕ) : earlier.getD r false = if r < w then value C x r else false := by
    by_cases hr : r < w
    · rw [ite_eq_left hr]
      change earlier.getD r false = (run C.gates (List.ofFn x)).getD r false
      rw [split]
      exact (run_getD _ earlier r (by simpa only [plen] using hr)).symm
    · rw [ite_eq_right hr]
      exact List.getD_eq_default _ _ (by omega)
  change (run C.gates (List.ofFn x)).getD w false =
    g.op.eval (g.inputs.map fun r => if r < w then value C x r else false)
  rw (occs := [1]) [split]
  rw (occs := [1]) [run_cons]
  rw [run_getD _ _ _ (by simp [plen]), List.getD_append_right _ _ _ _ (by omega)]
  simp only [plen, Nat.sub_self, List.getD_cons_zero, read]

lemma gate_inputs {n : ℕ} (C : Circuit)
    (hG : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (w : ℕ) (hn : n ≤ w) (hw : w < n + C.size) :
    ∃ P : Finset ℕ, P.card ≤ 2 ∧ (∀ r ∈ P, r < w) ∧
      ∀ (x y : Fin n → Bool), (∀ r ∈ P, value C x r = true → value C y r = true) →
        value C x w = true → value C y w = true := by
  let g := C.gates[w - n]'(by unfold Circuit.size at hw; omega)
  obtain ⟨hop, hlen⟩ := hG g (List.getElem_mem _)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, g.inputs = [a, b] := by
    cases h : g.inputs with
    | nil => simp [h] at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [h] at hlen
      | cons b tail =>
        have : tail = [] := by simpa [h] using hlen
        exact ⟨a, b, by simp [this]⟩
  let P := ({a, b} : Finset ℕ).filter (· < w)
  refine ⟨P, (Finset.card_filter_le _ _).trans ?_, ?_, ?_⟩
  · by_cases h : a = b <;> simp [h, Finset.card_insert_of_notMem]
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro x y hxy hx
    have hr (r : ℕ) (hr : r ∈ ({a, b} : Finset ℕ)) :
        (if r < w then value C x r else false) = true →
        (if r < w then value C y r else false) = true := by
      by_cases h : r < w
      · simpa [h] using hxy r (Finset.mem_filter.mpr ⟨hr, h⟩)
      · simp [h]
    have ha := hr a (by simp)
    have hb := hr b (by simp)
    have formula (z : Fin n → Bool) :
        value C z w = g.op.eval
          [if a < w then value C z a else false, if b < w then value C z b else false] := by
      simpa [g, hab] using gate_value C z w hn hw
    rw [formula x] at hx
    rw [formula y]
    rcases hop with hop | hop
    · simp only [hop, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at hx ⊢
      exact ⟨ha hx.1, hb hx.2⟩
    · simp only [hop, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false,
        Bool.or_eq_true] at hx ⊢
      exact hx.imp ha hb

lemma value_mono {n : ℕ} (C : Circuit)
    (hG : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (x y : Fin n → Bool) (hxy : ∀ p, x p = true → y p = true) (w : ℕ) :
    value C x w = true → value C y w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hn : w < n
    · let p : Fin n := ⟨w, hn⟩
      change value C x p = true → value C y p = true
      simpa only [input_value] using hxy p
    by_cases hw : w < n + C.size
    · obtain ⟨P, _, hP, hstep⟩ := gate_inputs C hG w (by omega) hw
      exact hstep x y fun r hr => ih r (hP r hr)
    · simp [missing_value C x w (by omega)]

lemma cut {n : ℕ} (C : Circuit)
    (hG : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (G : Finset ℕ) (hGates : ∀ w ∈ G, n ≤ w ∧ w < n + C.size)
    (t : ℕ) (F : Finset ℕ) (hF : ∀ w ∈ F, w ∈ G → w < t) :
    ∃ B : Finset ℕ, Disjoint B G ∧ B.card ≤ F.card + (G.filter (· < t)).card ∧
      ∀ x y : Fin n → Bool, (∀ w ∈ B, value C x w = true → value C y w = true) →
        ∀ w ∈ F, value C x w = true → value C y w = true := by
  induction t generalizing F with
  | zero =>
    exact ⟨F, Finset.disjoint_left.mpr (fun w hw hg => by have := hF w hw hg; omega),
      Nat.le_add_right .., fun _ _ h => h⟩
  | succ t ih =>
    by_cases hex : t ∈ F ∧ t ∈ G
    · obtain ⟨P, hPcard, hP, hp⟩ := gate_inputs C hG t (hGates t hex.2).1 (hGates t hex.2).2
      let F' := F.erase t ∪ P
      have hF' : ∀ w ∈ F', w ∈ G → w < t := by
        intro w hw hg
        rcases Finset.mem_union.mp hw with hw | hw
        · have hne := (Finset.mem_erase.mp hw).1
          have hlt := hF w (Finset.mem_erase.mp hw).2 hg
          omega
        · exact hP w hw
      obtain ⟨B, hd, hc, hi⟩ := ih F' hF'
      have hsize : F'.card ≤ F.card + 1 := by
        have hu := Finset.card_union_le (F.erase t) P
        have he := Finset.card_erase_add_one hex.1
        change F'.card ≤ _ at hu
        omega
      have hfilter : G.filter (· < t + 1) = insert t (G.filter (· < t)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hg, hlt⟩
          by_cases h : w = t
          · exact Or.inl h
          · exact Or.inr ⟨hg, by omega⟩
        · rintro (rfl | ⟨hg, hlt⟩)
          · exact ⟨hex.2, by omega⟩
          · exact ⟨hg, by omega⟩
      refine ⟨B, hd, ?_, ?_⟩
      · rw [hfilter, Finset.card_insert_of_notMem (by simp)]
        omega
      · intro x y hxy w hw
        by_cases h : w = t
        · subst w
          exact hp x y fun r hr => hi x y hxy r (Finset.mem_union_right _ hr)
        · exact hi x y hxy w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hw⟩))
    · have hF' : ∀ w ∈ F, w ∈ G → w < t := by
        intro w hw hg
        have hne : w ≠ t := fun e => hex ⟨e ▸ hw, e ▸ hg⟩
        have hlt := hF w hw hg
        omega
      obtain ⟨B, hd, hc, hi⟩ := ih F hF'
      have hle : (G.filter (· < t)).card ≤ (G.filter (· < t + 1)).card :=
        Finset.card_le_card fun w hw =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by have := (Finset.mem_filter.mp hw).2; omega⟩
      exact ⟨B, hd, by omega, hi⟩

def support {n : ℕ} (C : Circuit) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p => value C (fun q => decide (q = p)) w = true)

lemma mem_support {n : ℕ} (C : Circuit) (w : ℕ) (p : Fin n) :
    p ∈ support C w ↔ value C (fun q => decide (q = p)) w = true := by
  simp [support]

lemma support_gate {n : ℕ} (C : Circuit) (w : ℕ) (h : 2 ≤ (support (n := n) C w).card) :
    n ≤ w ∧ w < n + C.size := by
  constructor
  · by_contra! hw
    let p : Fin n := ⟨w, hw⟩
    have hs : support C w ⊆ {p} := by
      intro q hq
      have hv := (mem_support C w q).mp hq
      change value C (fun r => decide (r = q)) p = true at hv
      simpa [input_value, eq_comm] using hv
    have hb := Finset.card_le_card hs
    simp at hb
    omega
  · by_contra! hw
    have hs : support (n := n) C w = ∅ := by
      ext q
      simp [mem_support, missing_value C _ w hw]
    simp [hs] at h

theorem small_case {α : Type} [DecidableEq α] (q : ℕ) (L : Finset α) (B : Finset ℕ)
    (S : ℕ → Finset α) (NL : Finset α → Prop) (p : α) (hp : p ∈ L) (D : Finset ℕ)
    (hD : ∀ w ∈ B, p ∈ S w → w ∈ D) (hDn : ∀ w ∈ D, ¬ S w ⊆ L) (hc : D.card < q)
    (hNL : ∀ Y, NL Y → q ≤ Y.card) :
    ∃ p ∈ L, ∃ Y : Finset α, Y.card ≤ q ∧ (∀ b ∈ Y, b ∉ L) ∧ ¬ NL Y ∧
      ∀ w ∈ B, p ∈ S w → ∃ b ∈ Y, b ∈ S w := by
  have hex (w : {w // w ∈ D}) : ∃ b, b ∈ S w.val ∧ b ∉ L := by
    by_contra! h
    exact hDn w.val w.property h
  choose f hf using hex
  refine ⟨p, hp, D.attach.image f, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le.trans (by simp)).trans hc.le
  · intro b hb
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hf w).2
  · intro h
    have h1 := hNL _ h
    have h2 : (D.attach.image f).card ≤ D.card := Finset.card_image_le.trans (by simp)
    omega
  · intro w hw hpw
    let d : {w // w ∈ D} := ⟨w, hD w hw hpw⟩
    exact ⟨f d, Finset.mem_image_of_mem f (Finset.mem_attach D d), (hf d).1⟩

theorem swap_case {α : Type} [DecidableEq α] (q : ℕ) (hq : 3 ≤ q) (L : Finset α) (B : Finset ℕ)
    (S : ℕ → Finset α) (NL : Finset α → Prop) (p : α) (hp : p ∈ L) (D : Finset ℕ)
    (hD : ∀ w ∈ B, p ∈ S w → w ∈ D) (hDn : ∀ w ∈ D, ¬ S w ⊆ L) (hc : D.card ≤ q)
    (w0 : ℕ) (hw0 : w0 ∈ D) (h2 : 2 ≤ (S w0 \ L).card)
    (hNL : ∀ Y, NL Y → q ≤ Y.card)
    (hNL2 : ∀ Y1 Y2 a b, NL Y1 → NL Y2 → a ≠ b → a ∈ Y1 → b ∈ Y1 → a ∈ Y2 → b ∈ Y2 → Y1 = Y2) :
    ∃ p ∈ L, ∃ Y : Finset α, Y.card ≤ q ∧ (∀ b ∈ Y, b ∉ L) ∧ ¬ NL Y ∧
      ∀ w ∈ B, p ∈ S w → ∃ b ∈ Y, b ∈ S w := by
  let D0 := D.erase w0
  have hex (w : {w // w ∈ D0}) : ∃ b, b ∈ S w.val ∧ b ∉ L := by
    by_contra! h
    exact hDn w.val (Finset.mem_of_mem_erase w.property) h
  choose f hf using hex
  let Y0 := D0.attach.image f
  have hY0c : Y0.card + 1 ≤ q := by
    have h1 : Y0.card ≤ D0.card := Finset.card_image_le.trans (by simp)
    have h2 : D0.card + 1 = D.card := Finset.card_erase_add_one hw0
    omega
  have hY0L : ∀ b ∈ Y0, b ∉ L := by
    intro b hb
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hf w).2
  obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S w0 \ L).card)
  rw [Finset.mem_sdiff] at hr1 hr2
  have good : ∀ r, r ∈ S w0 → r ∉ L →
      (insert r Y0).card ≤ q ∧ (∀ b ∈ insert r Y0, b ∉ L) ∧
      ∀ w ∈ B, p ∈ S w → ∃ b ∈ insert r Y0, b ∈ S w := by
    intro r hr hrL
    refine ⟨(Finset.card_insert_le _ _).trans hY0c, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hrL
      · exact hY0L b hb
    · intro w hw hpw
      by_cases hw' : w = w0
      · subst hw'
        exact ⟨r, Finset.mem_insert_self _ _, hr⟩
      · let d : {w // w ∈ D0} := ⟨w, Finset.mem_erase.mpr ⟨hw', hD w hw hpw⟩⟩
        exact ⟨f d, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_attach D0 d)),
          (hf d).1⟩
  obtain ⟨g1a, g1b, g1c⟩ := good r1 hr1.1 hr1.2
  obtain ⟨g2a, g2b, g2c⟩ := good r2 hr2.1 hr2.2
  by_cases n1 : NL (insert r1 Y0)
  · by_cases n2 : NL (insert r2 Y0)
    · exfalso
      have c1 := hNL _ n1
      have hY0 : 1 < Y0.card := by
        have := Finset.card_insert_le r1 Y0
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hY0
      have heq := hNL2 _ _ a b n1 n2 hab (Finset.mem_insert_of_mem ha)
        (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hr2m : r2 ∈ insert r1 Y0 := heq ▸ Finset.mem_insert_self r2 Y0
      rcases Finset.mem_insert.mp hr2m with h | h
      · exact hne h.symm
      · have : insert r2 Y0 = Y0 := Finset.insert_eq_of_mem h
        have c2 := hNL _ n2
        rw [this] at c2
        omega
    · exact ⟨p, hp, _, g2a, g2b, n2, g2c⟩
  · exact ⟨p, hp, _, g1a, g1b, n1, g1c⟩

theorem choose_point {α : Type} [DecidableEq α] (q : ℕ) (hq : 3 ≤ q) (L : Finset α)
    (hL : L.card = q + 1) (B : Finset ℕ) (hB : B.card ≤ q)
    (S : ℕ → Finset α) (NL : Finset α → Prop)
    (F1 : ∀ w ∈ B, S w ⊆ L → (S w).card ≤ 1)
    (F2 : ∀ w ∈ B, L ⊆ S w → 2 ≤ (S w \ L).card)
    (hNL : ∀ Y, NL Y → q ≤ Y.card)
    (hNL2 : ∀ Y1 Y2 a b, NL Y1 → NL Y2 → a ≠ b → a ∈ Y1 → b ∈ Y1 → a ∈ Y2 → b ∈ Y2 → Y1 = Y2) :
    ∃ p ∈ L, ∃ Y : Finset α, Y.card ≤ q ∧ (∀ b ∈ Y, b ∉ L) ∧ ¬ NL Y ∧
      ∀ w ∈ B, p ∈ S w → ∃ b ∈ Y, b ∈ S w := by
  let Cl := B.filter (fun w => S w ⊆ L)
  have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun w => S w ⊆ L)
  by_cases hc : Cl.Nonempty ∨ B.card < q
  · have hcov : (Cl.biUnion S).card < L.card := by
      have h := Finset.card_biUnion_le_card_mul Cl S 1
        (fun w hw => F1 w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2)
      have h2 : Cl.card ≤ B.card := Finset.card_filter_le _ _
      omega
    obtain ⟨p, hp, hpn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov
    let D := B.filter (fun w => ¬ S w ⊆ L ∧ p ∈ S w)
    apply small_case q L B S NL p hp D
    · intro w hw hpw
      refine Finset.mem_filter.mpr ⟨hw, fun hs => hpn ?_, hpw⟩
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hs⟩, hpw⟩
    · intro w hw
      exact (Finset.mem_filter.mp hw).2.1
    · have h1 : D.card ≤ (B.filter (fun w => ¬ S w ⊆ L)).card :=
        Finset.card_le_card (fun w hw => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.1⟩)
      rcases hc with hc | hc
      · have := hc.card_pos
        change 0 < (B.filter (fun w => S w ⊆ L)).card at this
        omega
      · omega
    · exact hNL
  · push Not at hc
    obtain ⟨hcl, hcard⟩ := hc
    have hn : ∀ w ∈ B, ¬ S w ⊆ L := by
      intro w hw hs
      exact Finset.notMem_empty w (hcl ▸ Finset.mem_filter.mpr ⟨hw, hs⟩)
    by_cases hall : ∃ p ∈ L, ∃ w ∈ B, p ∉ S w
    · obtain ⟨p, hp, w1, hw1, hpw1⟩ := hall
      let D := B.filter (fun w => p ∈ S w)
      apply small_case q L B S NL p hp D
      · intro w hw hpw
        exact Finset.mem_filter.mpr ⟨hw, hpw⟩
      · intro w hw
        exact hn w (Finset.mem_filter.mp hw).1
      · have : D.card < B.card := Finset.card_lt_card
          (Finset.filter_ssubset.mpr ⟨w1, hw1, hpw1⟩)
        omega
      · exact hNL
    · push Not at hall
      obtain ⟨w0, hw0⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
      exact swap_case q hq L B S NL p hp B (fun w hw _ => hw) hn hB w0 hw0
        (F2 w0 hw0 (fun r hr => hall r hr w0 hw0)) hNL hNL2

theorem inter_le {n : ℕ} (I : Fin n → Fin n → Prop) [DecidableRel I]
    (hu : ∀ a b : Fin n, a ≠ b → ∃! l : Fin n, I a l ∧ I b l) (l l' : Fin n) (h : l ≠ l') :
    (Finset.univ.filter (fun p => I p l) ∩ Finset.univ.filter (fun p => I p l')).card ≤ 1 := by
  by_contra! hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨m, _, hm⟩ := hu a b hab
  exact h ((hm l ⟨ha.1, hb.1⟩).trans (hm l' ⟨ha.2, hb.2⟩).symm)

theorem sub_big {α : Type} [DecidableEq α] (q : ℕ) (s A A' : Finset α) (hA' : A'.card = q + 1)
    (hi : (A' ∩ A).card ≤ 1) (h : A' ⊆ s) : q ≤ (s \ A).card := by
  have h1 : A' \ A ⊆ s \ A := Finset.sdiff_subset_sdiff h le_rfl
  have h2 := Finset.card_sdiff_add_card_inter A' A
  have h3 := Finset.card_le_card h1
  omega

def own {n : ℕ} (C : Circuit) (A : Finset (Fin n)) : Finset ℕ :=
  (Finset.Ico n (n + C.size)).filter fun w => 2 ≤ (support (n := n) C w).card ∧
    (support C w ⊆ A ∨ (A ⊆ support C w ∧ (support (n := n) C w \ A).card = 1))

theorem card_own {n q : ℕ} (I : Fin n → Fin n → Prop) [DecidableRel I] (C : Circuit)
    (hG : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (l : Fin n) (o : ℕ) (hq : 3 ≤ q)
    (hl : ∀ l : Fin n, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hu : ∀ a b : Fin n, a ≠ b → ∃! l : Fin n, I a l ∧ I b l)
    (hpt : ∀ p : Fin n, I p l → value C (fun a => decide (a = p)) o = true)
    (hsp : ∀ x : Fin n → Bool, (Finset.univ.filter (fun b => x b = true)).card ≤ q →
      (∀ b, x b = true → ¬ I b l) →
      (¬ ∃ m, m ≠ l ∧ ∀ b, x b = true ↔ (I b m ∧ ¬ I b l)) → value C x o = false) :
    q ≤ (own C (Finset.univ.filter (fun p => I p l))).card := by
  classical
  set A := Finset.univ.filter (fun p => I p l) with hA
  let G := own C A
  by_contra! hsmall
  have hgate : ∀ w ∈ G, n ≤ w ∧ w < n + C.size :=
    fun w hw => Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1
  obtain ⟨B, hd, hBcard, hcut⟩ := cut C hG G hgate (n + C.size) {o}
    (fun w _ hw => (hgate w hw).2)
  have hb : B.card ≤ q := by
    have hfilter := Finset.card_filter_le G (fun w => w < n + C.size)
    simp only [Finset.card_singleton] at hBcard
    change G.card < q at hsmall
    omega
  let NL : Finset (Fin n) → Prop := fun Y => ∃ m, m ≠ l ∧ ∀ b, b ∈ Y ↔ (I b m ∧ ¬ I b l)
  have hNL : ∀ Y, NL Y → q ≤ Y.card := by
    rintro Y ⟨m, hm, hY⟩
    have e : Y = Finset.univ.filter (fun p => I p m) \ A := by
      ext b
      simp [hY b, A]
    rw [e]
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun p => I p m)) A
    have h2 : (Finset.univ.filter (fun p => I p m) ∩ A).card ≤ 1 := inter_le I hu m l hm
    have h3 := hl m
    omega
  have hNL2 : ∀ Y1 Y2 a b, NL Y1 → NL Y2 → a ≠ b → a ∈ Y1 → b ∈ Y1 → a ∈ Y2 → b ∈ Y2 →
      Y1 = Y2 := by
    rintro Y1 Y2 a b ⟨m1, -, h1⟩ ⟨m2, -, h2⟩ hab ha1 hb1 ha2 hb2
    obtain ⟨m, _, hm⟩ := hu a b hab
    have e : m1 = m2 := (hm m1 ⟨((h1 a).mp ha1).1, ((h1 b).mp hb1).1⟩).trans
      (hm m2 ⟨((h2 a).mp ha2).1, ((h2 b).mp hb2).1⟩).symm
    subst e
    ext c
    rw [h1 c, h2 c]
  have F1 : ∀ w ∈ B, support C w ⊆ A → (support (n := n) C w).card ≤ 1 := by
    intro w hw hs
    by_contra! hlarge
    exact Finset.disjoint_left.mp hd hw (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr (support_gate C w (by omega)), by omega, Or.inl hs⟩)
  have F2 : ∀ w ∈ B, A ⊆ support C w → 2 ≤ (support (n := n) C w \ A).card := by
    intro w hw hs
    have hAc : A.card = q + 1 := hl l
    have hsc := Finset.card_le_card hs
    by_contra! hlt
    rcases (by omega : (support (n := n) C w \ A).card = 0 ∨
        (support (n := n) C w \ A).card = 1) with h0 | h1
    · have hsub : support C w ⊆ A :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have := F1 w hw hsub
      omega
    · exact Finset.disjoint_left.mp hd hw (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr (support_gate C w (by omega)), by omega, Or.inr ⟨hs, h1⟩⟩)
  obtain ⟨p, hp, Y, hYc, hYL, hYN, hYhit⟩ :=
    choose_point q hq A (hl l) B hb (fun w => support C w) NL F1 F2 hNL hNL2
  let y : Fin n → Bool := fun r => decide (r ∈ Y)
  have hyf : value C y o = false := by
    apply hsp y
    · have e : Finset.univ.filter (fun r => y r = true) = Y := by
        ext r
        simp [y]
      rwa [e]
    · intro b hb hI
      exact hYL b (by simpa [y] using hb) (by simp [A, hI])
    · rintro ⟨m, hm, h⟩
      exact hYN ⟨m, hm, fun b => by rw [← h b]; simp [y]⟩
  have hyt : value C y o = true := by
    apply hcut (fun r => decide (r = p)) y _ o (Finset.mem_singleton_self o)
      (hpt p (by simpa [A] using hp))
    intro w hw hx
    obtain ⟨b, hbY, hbw⟩ := hYhit w hw ((mem_support C w p).mpr hx)
    apply value_mono C hG (fun r => decide (r = b)) y _ w ((mem_support C w b).mp hbw)
    intro r hr
    have he : r = b := of_decide_eq_true hr
    subst he
    simp [y, hbY]
  simp [hyf] at hyt

end PEqualNP.Outside.L_meta_1847

open PEqualNP.Outside.L_meta_1847 in
theorem PEqualNP.Outside.L_meta_1847 :
∀ (qnx Nnx : ℕ) (Inx : Fin Nnx → Fin Nnx → Prop) [DecidableRel Inx] (Cnx : PEqualNP.CircuitLowerBounds.Circuit) (onx : Fin Nnx → ℕ), 3 ≤ qnx → Nnx = qnx ^ 2 + qnx + 1 → (∀ lnxx2 : Fin Nnx, (Finset.univ.filter (fun pnxx1 => Inx pnxx1 lnxx2)).card = qnx + 1) → (∀ panx pbnx : Fin Nnx, panx ≠ pbnx → ∃! lbnx : Fin Nnx, Inx panx lbnx ∧ Inx pbnx lbnx) → ((∀ gnx ∈ Cnx.gates, (gnx.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ gnx.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ gnx.inputs.length = 2) ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack Nnx Cnx) → (∀ lnx pnx : Fin Nnx, Inx pnx lnx → (Cnx.wires (List.ofFn (fun anx : Fin Nnx => decide (anx = pnx)))).getD (onx lnx) false = true) → (∀ (lnxx1 : Fin Nnx) (xnx : Fin Nnx → Bool), (Finset.univ.filter (fun bnx : Fin Nnx => xnx bnx = true)).card ≤ qnx → (∀ bnxx1 : Fin Nnx, xnx bnxx1 = true → ¬ Inx bnxx1 lnxx1) → (¬ ∃ mnx : Fin Nnx, mnx ≠ lnxx1 ∧ ∀ bnxx2 : Fin Nnx, xnx bnxx2 = true ↔ (Inx bnxx2 mnx ∧ ¬ Inx bnxx2 lnxx1)) → (Cnx.wires (List.ofFn xnx)).getD (onx lnxx1) false = false) → Nnx * qnx ≤ Cnx.size := by
  classical
  intro q N I _ C o hq hN hl hu hC hpt hsp
  let A : Fin N → Finset (Fin N) := fun l => Finset.univ.filter (fun p => I p l)
  let G : Fin N → Finset ℕ := fun l => own C (A l)
  have hd : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint G := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun w hwi hwj => ?_
    have hi := (Finset.mem_filter.mp hwi).2
    have hj := (Finset.mem_filter.mp hwj).2
    have k1 : A j ⊆ support C w → q ≤ (support (n := N) C w \ A i).card :=
      sub_big q _ (A i) (A j) (hl j) (inter_le I hu j i (Ne.symm hij))
    have k2 : A i ⊆ support C w → q ≤ (support (n := N) C w \ A j).card :=
      sub_big q _ (A j) (A i) (hl i) (inter_le I hu i j hij)
    have e1 : support C w ⊆ A i → (support (n := N) C w \ A i).card = 0 := fun h =>
      Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr h)
    have e2 : support C w ⊆ A j → (support (n := N) C w \ A j).card = 0 := fun h =>
      Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr h)
    have hij' : (A i ∩ A j).card ≤ 1 := inter_le I hu i j hij
    rcases hi with ⟨h2, hi | ⟨hi1, hi2⟩⟩ <;> rcases hj.2 with hj' | ⟨hj1, hj2⟩
    · have := Finset.card_le_card (Finset.subset_inter hi hj')
      change (support (n := N) C w).card ≤ (A i ∩ A j).card at this
      omega
    · have := k1 hj1
      have := e1 hi
      omega
    · have := k2 hi1
      have := e2 hj'
      omega
    · have := k1 hj1
      omega
  calc N * q = ∑ _l : Fin N, q := by simp
    _ ≤ ∑ l : Fin N, (G l).card := Finset.sum_le_sum fun l _ =>
      card_own I C hC.1 l (o l) hq hl hu (hpt l) (hsp l)
    _ = (Finset.univ.biUnion G).card := (Finset.card_biUnion hd).symm
    _ ≤ (Finset.Ico N (N + C.size)).card := Finset.card_le_card fun w hw => by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hi).1
    _ = C.size := by simp
