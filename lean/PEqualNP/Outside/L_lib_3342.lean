import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3342

private def allowed (m k d : Nat) : Prop :=
  min d (m-d) ≤ (k-1)/2 ∨ (k % 2 = 0 ∧ d = (k-1)/2+1)

private theorem allowed_iff {m k d : Nat} (hk : 2 ≤ k) (hm : k ≤ m) (hd : d < m) :
    allowed m k d ↔ d ≤ k/2 ∨ m - (k-1)/2 ≤ d := by
  unfold allowed
  rw [min_le_iff]
  omega

private noncomputable def offsets (m k : Nat) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun d => allowed m k d.val

private theorem offset_count {m k : Nat} (hk : 2 ≤ k) (hm : k ≤ m) :
    (offsets m k).card = k := by
  classical
  let enc (t : Fin k) : Fin m := ⟨if t.val ≤ k/2 then t.val else m-k+t.val, by
    have := t.isLt
    split <;> omega⟩
  have he (t : Fin k) : enc t ∈ offsets m k := by
    simp only [offsets, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [allowed_iff hk hm (enc t).isLt]
    dsimp [enc]
    split <;> omega
  symm
  conv_lhs => rw [← Finset.card_fin k]
  apply Finset.card_bij (fun t _ => enc t) (fun t _ => he t)
  · intro a _ b _ hab
    apply Fin.ext
    have h := congrArg Fin.val hab
    dsimp [enc] at h
    split at h <;> split at h <;> omega
  · intro d hd
    have h := (Finset.mem_filter.mp hd).2
    rw [allowed_iff hk hm d.isLt] at h
    let t : Fin k := ⟨if d.val ≤ k/2 then d.val else d.val-(m-k), by
      have := d.isLt
      split <;> omega⟩
    refine ⟨t, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp [enc,t]
    split <;> (try split) <;> omega

private abbrev Vertex (q m : Nat) := Fin q × Fin m

private noncomputable def edges (q m k : Nat) : Finset (Vertex q m × Vertex q m) := by
  classical
  exact Finset.univ.filter fun e => e.1.1 < e.2.1 ∧
    allowed m k ((m + e.2.2.val - e.1.2.val) % m)

private theorem mem_edges {q m k : Nat} [NeZero m] (e : Vertex q m × Vertex q m) :
    e ∈ edges q m k ↔ e.1.1 < e.2.1 ∧ e.2.2 - e.1.2 ∈ offsets m k := by
  have eq : m + e.2.2.val - e.1.2.val = e.2.2.val + (m-e.1.2.val) := by
    have := e.1.2.isLt
    omega
  simp [edges, offsets, Fin.val_sub, eq, Nat.add_comm]

private theorem pair_count {q m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    {i j : Fin q} (hij : i < j) :
    ((edges q m k).filter fun e => e.1.1 = i ∧ e.2.1 = j).card = k*m := by
  classical
  trans ((offsets m k) ×ˢ (Finset.univ : Finset (Fin m))).card
  swap
  · simp [offset_count hk hm]
  apply Finset.card_bij' (fun (e : Vertex q m × Vertex q m) _ => (e.2.2-e.1.2, e.1.2))
    (fun p _ => ((i,p.2),(j,p.1+p.2)))
  · intro e he
    simpa using ((mem_edges e).mp (Finset.mem_filter.mp he).1).2
  · intro p hp
    simpa [mem_edges, hij] using (Finset.mem_product.mp hp).1
  · rintro ⟨⟨a,x⟩,b,y⟩ he
    obtain ⟨rfl,rfl⟩ := (Finset.mem_filter.mp he).2
    simp
  · intro p _
    simp

private theorem degree {q m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    (u : Vertex q m) (j : Fin q) (hne : u.1 ≠ j) :
    ((edges q m k).filter fun e =>
      (e.1 = u ∧ e.2.1 = j) ∨ (e.2 = u ∧ e.1.1 = j)).card = k := by
  classical
  trans (offsets m k).card
  swap
  · exact offset_count hk hm
  rcases lt_or_gt_of_ne hne with h | h
  · apply Finset.card_bij' (fun e _ => e.2.2-e.1.2) (fun d _ => (u,(j,d+u.2)))
    · intro e he
      exact ((mem_edges e).mp (Finset.mem_filter.mp he).1).2
    · intro d hd
      simp [mem_edges, h, hd]
    · rintro ⟨a,b,y⟩ he
      obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
      have hl := ((mem_edges _).mp he).1
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp
      · exact (lt_asymm h hl).elim
    · simp
  · apply Finset.card_bij' (fun e _ => e.2.2-e.1.2) (fun d _ => ((j,u.2-d),u))
    · intro e he
      exact ((mem_edges e).mp (Finset.mem_filter.mp he).1).2
    · intro d hd
      simp [mem_edges, h, hd]
    · rintro ⟨⟨a,x⟩,b⟩ he
      obtain ⟨he,hp⟩ := Finset.mem_filter.mp he
      have hl := ((mem_edges _).mp he).1
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (lt_asymm h hl).elim
      · simp
    · simp

private noncomputable def failures {q m : Nat} (k : Nat) (w : Vertex q m → Fin q) :=
  (edges q m k).filter fun e => w e.1 = w e.2

private theorem single_count {q m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    {w : Vertex q m → Fin q} {g : Equiv.Perm (Fin q)} {v : Vertex q m}
    (hv : w v ≠ g v.1) (hw : ∀ u, u ≠ v → w u = g u.1) :
    (failures k w).card = k := by
  classical
  let j := g.symm (w v)
  have hj : v.1 ≠ j := fun h => hv (by simp [h, j])
  conv_rhs => rw [← degree hk hm v j hj]
  apply congrArg Finset.card
  ext e
  simp only [failures, Finset.mem_filter, and_congr_right_iff]
  intro he
  have hab := ((mem_edges e).mp he).1.ne
  have hgj : g j = w v := g.apply_symm_apply _
  by_cases ha : e.1 = v <;> by_cases hb : e.2 = v
  · exact (hab (by rw [ha,hb])).elim
  · simp [ha,hb,hw _ hb,← hgj, eq_comm]
  · simp [ha,hb,hw _ ha,← hgj]
  · simp [ha,hb,hw _ ha,hw _ hb,hab]

private def pt {q m : Nat} [NeZero m] (i : Fin q) (f : Fin q → Fin m)
    (t x : Fin m) (a : Fin q) : Vertex q m :=
  (a, if a = i then x else t + f a)

private def atCell {q m : Nat} [NeZero m] (i : Fin q) (f : Fin q → Fin m)
    (t : Fin m) (e : Vertex q m × Vertex q m) : Prop :=
  (e.1.1 ≠ i → e.1.2 = t + f e.1.1) ∧ (e.2.1 ≠ i → e.2.2 = t + f e.2.1)

private theorem unique_cell {q m k : Nat} [NeZero m] {i : Fin q} {f : Fin q → Fin m}
    {s t : Fin m} {e : Vertex q m × Vertex q m} (he : e ∈ edges q m k)
    (hs : atCell i f s e) (ht : atCell i f t e) : s = t := by
  have hn := ((mem_edges e).mp he).1.ne
  by_cases h : e.1.1 = i
  · have h' : e.2.1 ≠ i := fun hh => hn (h.trans hh.symm)
    exact add_right_cancel ((hs.2 h').symm.trans (ht.2 h'))
  · exact add_right_cancel ((hs.1 h).symm.trans (ht.1 h))

private theorem offset_between {m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    (a b : Nat) (ha : a < m) (hb : b < m)
    (hl : a ≤ b + (k-1)/2) (hr : b ≤ a + k/2) :
    (⟨b,hb⟩ : Fin m) - ⟨a,ha⟩ ∈ offsets m k := by
  simp only [offsets, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [allowed_iff hk hm (Fin.isLt _), Fin.val_sub]
  change (m - a + b) % m ≤ k/2 ∨ m - (k-1)/2 ≤ (m-a+b)%m
  by_cases h : a ≤ b
  · rw [show m-a+b = m+(b-a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private def shift {q m : Nat} (k : Nat) (hk : 2 ≤ k) (hm : k ≤ m)
    (i a : Fin q) : Fin m :=
  ⟨if a < i then (k-1)/2 else k/2, by split <;> omega⟩

private def compatible {q m : Nat} [NeZero m] (k : Nat) (i : Fin q) (f : Fin q → Fin m) :=
  ∀ (t : Fin m) (s : Fin m), s.val < k → ∀ a b, a < b →
    (pt i f t (t+s) a, pt i f t (t+s) b) ∈ edges q m k

private theorem shift_compat {q m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    (i : Fin q) : compatible k i (shift k hk hm i) := by
  intro t s hs a b hab
  rw [mem_edges]
  refine ⟨hab,?_⟩
  simp only [pt, ← add_ite, add_sub_add_left_eq_sub]
  let d (c : Fin q) := if c = i then s else shift k hk hm i c
  change d b - d a ∈ offsets m k
  apply offset_between hk hm (d a).val (d b).val (d a).isLt (d b).isLt
  all_goals
    dsimp [d,shift]
    split <;> split <;> (repeat' split) <;> simp_all <;> omega

private def mixed {m q : Nat} [NeZero m] (k : Nat) (w : Fin m → Fin q) (t : Fin m) :=
  ∃ a b : Fin m, a.val < k ∧ b.val < k ∧ w (t+a) ≠ w (t+b)

private theorem cell_witness {q m k : Nat} [NeZero m] {i : Fin q} {f : Fin q → Fin m}
    (hc : compatible k i f) (w : Vertex q m → Fin q) (t : Fin m)
    {a b : Fin m} (ha : a.val < k) (hb : b.val < k) (hn : w (i,t+a) ≠ w (i,t+b)) :
    ∃ e ∈ failures k w, atCell i f t e ∧
      (e.1.1 = i → e.1.2 = t+a ∨ e.1.2 = t+b) ∧
      (e.2.1 = i → e.2.2 = t+a ∨ e.2.2 = t+b) := by
  classical
  let g (s : Fin m) (j : Fin q) := w (pt i f t (t+s) j)
  have h : ¬ Function.Injective (g a) ∨ ¬ Function.Injective (g b) := by
    by_contra! H
    obtain ⟨j,hj⟩ := (Finite.injective_iff_surjective.mp H.1) (g b i)
    by_cases he : j = i
    · subst j
      exact hn (by simpa [g,pt] using hj)
    · have hsame : g a j = g b j := by simp [g,pt,he]
      exact he (H.2 (hsame.symm.trans hj))
  have aux (s : Fin m) (h : ¬ Function.Injective (g s)) :
      ∃ j l, j < l ∧ g s j = g s l := by
    simp only [Function.Injective, not_forall] at h
    obtain ⟨j,l,h1,h2⟩ := h
    rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨j,l,h,h1⟩
    · exact ⟨l,j,h,h1.symm⟩
  obtain ⟨s,hs,h',H⟩ : ∃ s : Fin m, s.val < k ∧ (s = a ∨ s = b) ∧ ¬ Function.Injective (g s) := by
    rcases h with h | h
    · exact ⟨a,ha,Or.inl rfl,h⟩
    · exact ⟨b,hb,Or.inr rfl,h⟩
  obtain ⟨j,l,hl,he⟩ := aux s H
  refine ⟨_, Finset.mem_filter.mpr ⟨hc t s hs j l hl,he⟩, ?_, ?_, ?_⟩
  all_goals rcases h' with rfl | rfl <;> by_cases hj : j = i <;> by_cases hh : l = i <;>
    simp [atCell,pt,hj,hh]

private noncomputable def mixedSet {m q : Nat} [NeZero m] (k : Nat) (w : Fin m → Fin q) := by
  classical
  exact (Finset.univ : Finset (Fin m)).filter (mixed k w)

private theorem mixed_bound {q m k : Nat} [NeZero m] (i : Fin q) (f : Fin q → Fin m)
    (hc : compatible k i f) (w : Vertex q m → Fin q) (S : Finset (Vertex q m × Vertex q m))
    (hS : ∀ t e, e ∈ failures k w → atCell i f t e → e ∈ S) :
    (mixedSet k (fun z => w (i,z))).card ≤ S.card := by
  classical
  let M := mixedSet k (fun z => w (i,z))
  have H (t : M) : ∃ e ∈ failures k w, atCell i f t.val e := by
    obtain ⟨a,b,ha,hb,hn⟩ := (Finset.mem_filter.mp t.property).2
    obtain ⟨e,he,ht,_⟩ := cell_witness hc w t ha hb hn
    exact ⟨e,he,ht⟩
  choose edge he ht using H
  apply Finset.card_le_card_of_injective (f := fun t : M => (⟨edge t,hS _ _ (he t) (ht t)⟩ : S))
  intro t u eq
  have hv := congrArg Subtype.val eq
  apply Subtype.ext
  apply unique_cell (Finset.mem_filter.mp (he t)).1 (ht t)
  change edge t = edge u at hv
  rw [hv]
  exact ht u

private def near {q m : Nat} (v : Fin m → Fin q) :=
  ∃ c z, ∀ x, x ≠ z → v x = c

open Fin.NatCast

private theorem window_count {q m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    (v : Fin m → Fin q) (hn : ¬ ∀ x, v x = v 0) (t : Fin m) (ht : ¬ mixed k v t) :
    k ≤ (mixedSet k v).card ∧
    (3 ≤ k → (mixedSet k v).card ≤ k → near v) := by
  classical
  let p (n : Nat) := t + (n : Fin m)
  have hp (n : Nat) (h : n < m) : ((n : Fin m)).val = n := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt h]
  have hclean (n : Nat) (h : n < k) : v (p n) = v t := by
    by_contra hh
    apply ht
    refine ⟨(n : Fin m),0,by rw [hp n (by omega)]; omega,by simp; omega,?_⟩
    simpa [p] using hh
  let D := Finset.univ.filter (fun d : Fin m => v (t+d) ≠ v t)
  have hd : D.Nonempty := by
    by_contra! hh
    have h (x : Fin m) : v x = v t := by
      by_contra hx
      have hmem : x-t ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hx⟩
      simp [hh] at hmem
    exact hn fun x => (h x).trans (h 0).symm
  let x := (D.min' hd).val
  let y := (D.max' hd).val
  have hx := (D.min' hd).isLt
  have hy := (D.max' hd).isLt
  change x < m at hx
  change y < m at hy
  have hxmem := D.min'_mem hd
  have hymem := D.max'_mem hd
  have hdirty (d : D) : v (p d.val.val) ≠ v t := by simpa [p] using (Finset.mem_filter.mp d.property).2
  have hdx := hdirty ⟨_,hxmem⟩
  have hdy := hdirty ⟨_,hymem⟩
  change v (p x) ≠ v t at hdx
  change v (p y) ≠ v t at hdy
  have hext (n : Nat) (hnm : n < m) (hh : v (p n) ≠ v t) : x ≤ n ∧ n ≤ y := by
    let d : Fin m := ⟨n,hnm⟩
    have he : (n : Fin m) = d := Fin.ext (hp n hnm)
    have hmem : d ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [p,he] using hh⟩
    exact ⟨D.min'_le d hmem,D.le_max' d hmem⟩
  have hxy := (hext x hx hdx).2
  have hkx : k ≤ x := by by_contra! h; exact hdx (hclean _ h)
  have hpre : v (p (x-1)) = v t := by
    by_contra hp
    have := (hext (x-1) (by omega) hp).1
    omega
  have hpost : v (p (y+1)) = v t := by
    by_cases h : y+1 < m
    · by_contra hp
      have := (hext (y+1) h hp).2
      omega
    · simp [p, show y+1=m by omega]
  have mix (z a b : Nat) (hza : z ≤ a) (hzb : z ≤ b) (ha : a < z+k)
      (hb : b < z+k) (hh : v (p a) ≠ v (p b)) : p z ∈ mixedSet k v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨((a-z : Nat) : Fin m),
      ((b-z : Nat) : Fin m),by rw [hp _ (by omega)]; omega,by rw [hp _ (by omega)]; omega,?_⟩⟩
    simpa [p,add_assoc,← Nat.cast_add,Nat.add_sub_of_le hza,Nat.add_sub_of_le hzb] using hh

  let N := k + if x < y ∧ 3 ≤ k then 1 else 0
  let start (n : Fin N) := if n.val < k-1 then x+1-k+n.val else if n.val = k-1 then y else y-1
  have hs (n : Fin N) : start n < m := by dsimp [start]; split <;> (try split) <;> omega
  have hmixed (n : Fin N) : p (start n) ∈ mixedSet k v := by
    have hn := n.isLt
    dsimp [N] at hn
    dsimp [start]
    split
    · exact mix (x+1-k+n.val) x (x-1) (by omega) (by omega) (by omega) (by omega) (by rwa [hpre])
    · split
      · exact mix y y (y+1) (by omega) (by omega) (by omega) (by omega) (by rwa [hpost])
      · split at hn <;> try omega
        exact mix (y-1) y (y+1) (by omega) (by omega) (by omega) (by omega) (by rwa [hpost])
  have hc : N ≤ (mixedSet k v).card := by
    rw [← Finset.card_fin N]
    apply Finset.card_le_card_of_injOn (fun n : Fin N => p (start n)) (fun n _ => hmixed n)
    intro a _ b _ h
    have hval := congrArg Fin.val (add_left_cancel h : (start a : Fin m) = (start b : Fin m))
    rw [hp _ (hs a),hp _ (hs b)] at hval
    have H (u : Fin N) : u.val < k ∨ (u.val = k ∧ x < y ∧ 3 ≤ k) := by
      have hu := u.isLt
      change u.val < k + (if x < y ∧ 3 ≤ k then 1 else 0) at hu
      split at hu <;> omega
    have ha := H a
    have hb := H b
    apply Fin.ext
    dsimp [start] at hval
    (repeat' split at hval) <;> omega
  refine ⟨by dsimp [N] at hc; split at hc <;> omega, ?_⟩
  intro hk3 hle
  have heq : x = y := by dsimp [N] at hc; split at hc <;> omega
  refine ⟨v t,p x,?_⟩
  intro z hz
  let d := z-t
  have hpd : p d.val = z := by simp [p,d]
  by_contra hn
  have H := hext d.val d.isLt (hpd ▸ hn)
  exact hz (hpd.symm.trans (congrArg p (by omega)))

private theorem full_edge {q m : Nat} [NeZero m] (hm : 2 ≤ m) {e : Vertex q m × Vertex q m}
    (h : e.1.1 < e.2.1) : e ∈ edges q m m := by
  classical
  rw [mem_edges]
  refine ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [allowed_iff hm (le_refl _) (Fin.isLt _)]
  omega

private theorem full_near {q m : Nat} [NeZero m] (hm : 2 ≤ m) (i : Fin q)
    (w : Vertex q m → Fin q) (hsize : (failures m w).card = m) : near (fun x => w (i,x)) := by
  classical
  by_contra hn
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (failures m w).card by omega)
  let one : Fin m := ⟨1, by omega⟩
  have hone : one ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)

  let f (a : Fin q) : Fin m := if a = e.2.1 then e.2.2-e.1.2+one else 0
  have hc : compatible m i f := fun _ _ _ _ _ h => full_edge hm h
  have hrows := ((mem_edges _).mp (Finset.mem_filter.mp he).1).1.ne
  let z := if e.1.1 = i then e.1.2 else e.2.2
  obtain ⟨x,hx⟩ : ∃ x : Fin m, x ≠ z := by
    by_cases hz : z = 0
    · exact ⟨one,hz ▸ hone⟩
    · exact ⟨0,Ne.symm hz⟩
  obtain ⟨y,hy,hxy⟩ : ∃ y : Fin m, y ≠ z ∧ w (i,x) ≠ w (i,y) := by
    by_contra! H
    exact hn ⟨w (i,x),z,fun y hy => (H y hy).symm⟩
  have H (t : Fin m) : ∃ a ∈ (failures m w).erase e, atCell i f t a := by
    obtain ⟨a,ha,ht,h1,h2⟩ := cell_witness hc w t (x-t).isLt (y-t).isLt (by simpa using hxy)
    refine ⟨a,Finset.mem_erase.mpr ⟨?_,ha⟩,ht⟩
    rintro rfl
    by_cases hi : a.1.1 = i
    · have h := h1 hi
      simp only [add_sub_cancel] at h
      simp only [z,hi,ite_true] at hx hy
      grind
    by_cases hj : a.2.1 = i
    · have h := h2 hj
      simp only [add_sub_cancel] at h
      simp only [z,hi,ite_false] at hx hy
      grind
    have h := ht.1 hi
    simp [f,hrows] at h
    have hh := ht.2 hj
    simp [f,← h,← add_assoc] at hh
    exact hone (by simpa using hh)
  choose a ha ht using H
  have hb : m ≤ ((failures m w).erase e).card := by
    conv_lhs => rw [← Finset.card_fin m]
    apply Finset.card_le_card_of_injOn a (fun t _ => ha t)
    intro t _ u _ heq
    exact unique_cell (Finset.mem_filter.mp (Finset.mem_erase.mp (ha t)).2).1 (ht t) (heq ▸ ht u)
  rw [Finset.card_erase_of_mem he,hsize] at hb
  omega

private theorem row_bound {q m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    (w : Vertex q m → Fin q) (i : Fin q) (hn : ¬ ∀ x, w (i,x) = w (i,0)) :
    k ≤ (failures k w).card ∧ (3 ≤ k → (failures k w).card ≤ k → near (fun x => w (i,x))) := by
  classical
  let v (x : Fin m) := w (i,x)
  have hb := mixed_bound i _ (shift_compat hk hm i) w (failures k w) (fun _ _ h _ => h)
  by_cases hall : ∀ t, mixed k v t
  · have he : mixedSet k v = Finset.univ := Finset.ext fun t => by simp [mixedSet,hall]
    change (mixedSet k v).card ≤ _ at hb
    rw [he,Finset.card_fin] at hb
    refine ⟨by omega,fun _ h => ?_⟩
    obtain rfl : k = m := by omega
    exact full_near hk i w (by omega)
  · push Not at hall
    obtain ⟨t,ht⟩ := hall
    obtain ⟨hl,hr⟩ := window_count hk hm v hn t ht
    exact ⟨hl.trans hb,fun h3 hle => hr h3 (hb.trans hle)⟩

private noncomputable def fan {q m : Nat} (k : Nat) (u : Vertex q m) (j : Fin q) (z : Fin m) := by
  classical
  exact ((edges q m k).filter fun e =>
    (e.1 = u ∧ e.2.1 = j) ∨ (e.2 = u ∧ e.1.1 = j)).erase
      (if u.1 < j then (u,(j,z)) else ((j,z),u))

private theorem fan_size {q m k : Nat} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m)
    (u : Vertex q m) (j : Fin q) (z : Fin m) (h : u.1 ≠ j) : k-1 ≤ (fan k u j z).card := by
  classical
  unfold fan
  conv_lhs => rw [← degree hk hm u j h]
  exact Finset.pred_card_le_card_erase

private theorem fan_mem {q m k : Nat} [NeZero m]
    {u : Vertex q m} {j : Fin q} {z : Fin m} {e : Vertex q m × Vertex q m}
    (h : e ∈ fan k u j z) : e ∈ edges q m k ∧
    ((e.1 = u ∧ e.2.1 = j ∧ e.2.2 ≠ z) ∨ (e.2 = u ∧ e.1.1 = j ∧ e.1.2 ≠ z)) := by
  classical
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
  obtain ⟨he,hp⟩ := Finset.mem_filter.mp hm
  refine ⟨he,?_⟩
  have hl := ((mem_edges _).mp he).1
  rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · left
    refine ⟨h1,h2,fun hz => hn ?_⟩
    rw [ite_eq_left (show u.1 < j by simpa [h1,h2] using hl)]
    exact Prod.ext h1 (Prod.ext h2 hz)
  · right
    refine ⟨h1,h2,fun hz => hn ?_⟩
    rw [ite_eq_right (show ¬ u.1 < j by exact not_lt_of_gt (by simpa [h1,h2] using hl))]
    exact Prod.ext (Prod.ext h2 hz) h1

private theorem two_fans {q m k : Nat} [NeZero m] (hk : 3 ≤ k) (hm : k ≤ m)
    {w : Vertex q m → Fin q} {g : Fin q → Fin q} {z : Fin q → Fin m}
    (H : ∀ a x, x ≠ z a → w (a,x) = g a)
    {u v : Vertex q m} {j l : Fin q} (hu : u.1 ≠ j) (hv : v.1 ≠ l)
    (huj : w u = g j) (hvl : w v = g l) (hne : u ≠ v)
    (hn : v.1 = j → v.2 = z j) : k < (failures k w).card := by
  classical
  have sub (p : Vertex q m) (a : Fin q) (hh : w p = g a) :
      fan k p a (z a) ⊆ failures k w := by
    intro e he
    obtain ⟨hE,hp⟩ := fan_mem he
    apply Finset.mem_filter.mpr
    refine ⟨hE,?_⟩
    rcases hp with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · rw [h1,hh,← h2] at *
      exact (H _ _ h3).symm
    · rw [h1,hh,← h2] at *
      exact H _ _ h3
  have hd : Disjoint (fan k u j (z j)) (fan k v l (z l)) := by
    apply Finset.disjoint_left.mpr
    intro e h1 h2
    have ha := (fan_mem h1).2
    have hb := (fan_mem h2).2
    rcases ha with ⟨h,h',hn'⟩ | ⟨h,h',hn'⟩ <;>
      rcases hb with ⟨hh,_,_⟩ | ⟨hh,_,_⟩ <;> grind
  have hc := Finset.card_le_card (Finset.union_subset (sub u j huj) (sub v l hvl))
  rw [Finset.card_union_of_disjoint hd] at hc
  have ha := fan_size (by omega : 2 ≤ k) hm u j (z j) hu
  have hb := fan_size (by omega : 2 ≤ k) hm v l (z l) hv
  omega

private theorem near_perm {q m k : Nat} [NeZero m] (hk : 3 ≤ k) (hm : k ≤ m)
    (w : Vertex q m → Fin q) (hcard : (failures k w).card = k) :
    ∃ (g : Equiv.Perm (Fin q)) (v : Vertex q m), w v ≠ g v.1 ∧
      ∀ u, u ≠ v → w u = g u.1 := by
  classical
  have hh (a : Fin q) : near (fun x => w (a,x)) := by
    by_cases h : ∀ x, w (a,x) = w (a,0)
    · exact ⟨_,0,fun x _ => h x⟩
    · exact (row_bound (by omega) hm w a h).2 hk hcard.le
  choose g z H using hh
  have hginj : Function.Injective g := by
    intro i j he
    by_contra hn
    let S := (Finset.univ : Finset (Fin m)).erase (z i)
    have hs : S.card = m-1 := by simp [S]
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have hx' := (Finset.mem_erase.mp hx).1
    have hy' := (Finset.mem_erase.mp hy).1
    have hb := two_fans hk hm H (u := (i,x)) (v := (i,y)) hn hn ((H i x hx').trans he)
      ((H i y hy').trans he) (fun h => hxy (congrArg Prod.snd h)) (fun h => (hn h).elim)
    omega
  let G := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj)
  obtain ⟨v,hv⟩ : ∃ v : Vertex q m, w v ≠ g v.1 := by
    by_contra! hn
    have he : failures k w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e h
      obtain ⟨hE,hc⟩ := Finset.mem_filter.mp h
      rw [hn e.1,hn e.2] at hc
      exact ((mem_edges _).mp hE).1.ne (hginj hc)
    simp [he] at hcard
    omega
  refine ⟨G,v,hv,?_⟩
  intro u huv
  change w u = g u.1
  by_contra hu
  let j := G.symm (w u)
  let l := G.symm (w v)
  have hj : w u = g j := (G.apply_symm_apply _).symm
  have hl : w v = g l := (G.apply_symm_apply _).symm
  have h₁ : u.1 ≠ j := fun h => hu (h ▸ hj)
  have h₂ : v.1 ≠ l := fun h => hv (h ▸ hl)
  have hb := two_fans hk hm H h₁ h₂ hj hl huv (fun h => by
    by_contra hz
    exact hv (H v.1 v.2 (by simpa [h] using hz)))
  omega

end PEqualNP.Outside.L_lib_3342

theorem PEqualNP.Outside.L_lib_3342 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (q m k : Nat), 2 ≤ q → 2 ≤ k → k ≤ m →
  let C := Fin q
  let V := C × Fin m
  let r := (k-1)/2
  let E := (Finset.univ : Finset (V × V)).filter (fun e =>
    let i := e.1.1
    let j := e.2.1
    let x := e.1.2.val
    let y := e.2.2.val
    let d := (m + y - x) % m
    i < j ∧ (min d (m-d) ≤ r ∨ (k % 2 = 0 ∧ d = r+1)))
  let bad := fun (w : V → C) => (E.filter (fun e => w e.1 = w e.2)).card
  let planted := fun (w : V → C) => ∃ g : Equiv.Perm C, ∀ u : V, w u = g u.1
  let single := fun (w : V → C) => ∃ (g : Equiv.Perm C) (v : V),
    w v ≠ g v.1 ∧ ∀ u : V, u ≠ v → w u = g u.1
  (∀ i j : C, i < j → (E.filter (fun e => e.1.1 = i ∧ e.2.1 = j)).card = k*m) ∧
  (∀ (u : V) (j : C), u.1 ≠ j → (E.filter (fun e =>
    (e.1 = u ∧ e.2.1 = j) ∨ (e.2 = u ∧ e.1.1 = j))).card = k) ∧
  (∀ w : V → C, ¬ planted w → k ≤ bad w) ∧
  (∃ w : V → C, ¬ planted w ∧ bad w = k) ∧
  (3 ≤ k → ∀ w : V → C, bad w = k ↔ single w)) := by
  classical
  intro q m k hq hk hm C V r E bad planted single
  have : NeZero m := ⟨by omega⟩
  have hE : E = L_lib_3342.edges q m k := by ext; simp [E,L_lib_3342.edges,L_lib_3342.allowed,r]
  have hb (w : V → C) : bad w = (L_lib_3342.failures k w).card := by
    dsimp only [bad]
    rw [hE]
    apply congrArg Finset.card
    ext
    simp [L_lib_3342.failures]
  have hs {w : V → C} (h : single w) : bad w = k := by
    obtain ⟨g,v,hv,hw⟩ := h
    exact (hb w).trans (L_lib_3342.single_count hk hm hv hw)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    rw [hE]
    convert L_lib_3342.pair_count hk hm h using 1
    congr!
  · intro u j h
    rw [hE]
    convert L_lib_3342.degree hk hm u j h using 1
    congr!
  · intro w hnp
    by_contra! hh
    rw [hb] at hh
    have h (i : C) : ∀ x, w (i,x) = w (i,0) := by
      by_contra hn
      exact hh.not_ge (L_lib_3342.row_bound hk hm w i hn).1
    let g (i : C) := w (i,0)
    have hi : Function.Injective g := by
      intro i j he
      by_contra hn
      have aux {a b : C} (hab : a < b) (hgab : g a = g b) : False := by
        let S := (L_lib_3342.edges q m k).filter fun e => e.1.1 = a ∧ e.2.1 = b
        have hS : S ⊆ L_lib_3342.failures k w := by
          intro e hm
          obtain ⟨hee,h1,h2⟩ := Finset.mem_filter.mp hm
          apply Finset.mem_filter.mpr
          refine ⟨hee,(h e.1.1 e.1.2).trans (Eq.trans ?_ (h e.2.1 e.2.2).symm)⟩
          change g e.1.1 = g e.2.1
          rwa [h1,h2]
        have hc := Finset.card_le_card hS
        change ((L_lib_3342.edges q m k).filter _).card ≤ _ at hc
        rw [L_lib_3342.pair_count hk hm hab] at hc
        have := Nat.le_mul_of_pos_right k (by omega : 0 < m)
        omega
      rcases lt_or_gt_of_ne hn with hl | hl
      · exact aux hl he
      · exact aux hl he.symm
    exact hnp ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),fun u => h u.1 u.2⟩
  case refine_4 =>
    let a : C := ⟨0, by omega⟩
    let b : C := ⟨1, by omega⟩
    let v : V := (a,0)
    let w (u : V) := if u = v then b else u.1
    have hab : a ≠ b := fun he => Nat.zero_ne_one (congrArg Fin.val he)
    have hv : w v = b := ite_eq_left rfl
    refine ⟨w, ?_, hs ⟨Equiv.refl _,v, by simpa [hv,v] using hab.symm, ?_⟩⟩
    · rintro ⟨g,h⟩
      let u : V := (a,⟨1, by omega⟩)
      have hn : u ≠ v := fun he => by have := congrArg (fun p : V => p.2.val) he; simp [u,v] at this
      exact hab ((ite_eq_right hn : w u = a).symm.trans ((h u).trans ((h v).symm.trans hv)))
    · intro u hu
      exact ite_eq_right hu
  case refine_5 =>
    intro h w
    exact ⟨fun hh => L_lib_3342.near_perm h hm w ((hb w).symm.trans hh),hs⟩
