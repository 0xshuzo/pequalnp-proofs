import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28878_aux

open Finset

abbrev Digraph := ℕ → ℕ → Prop

noncomputable def out (E : Digraph) (S : Finset ℕ) (x : ℕ) : Finset ℕ := open Classical in
  S.filter (E x)

noncomputable def inc (E : Digraph) (S : Finset ℕ) (x : ℕ) : Finset ℕ := open Classical in
  S.filter (fun y => E y x)

lemma mem_out {E : Digraph} {S : Finset ℕ} {x y : ℕ} :
    y ∈ out E S x ↔ y ∈ S ∧ E x y := by classical exact mem_filter

lemma mem_inc {E : Digraph} {S : Finset ℕ} {x y : ℕ} :
    y ∈ inc E S x ↔ y ∈ S ∧ E y x := by classical exact mem_filter

def HasOut (E : Digraph) (T : Finset ℕ) : Prop :=
  T.Nonempty ∧ ∀ x ∈ T, ∃ y ∈ T, E x y

def Pack (E : Digraph) (S : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ S ∧ B ⊆ S ∧ HasOut E A ∧ HasOut E B ∧ Disjoint A B

lemma incoming_support (E : Digraph) (S : Finset ℕ)
    (ne : S.Nonempty) (pred : ∀ x ∈ S, ∃ y ∈ S, E y x) :
    ∃ T ⊆ S, HasOut E T := by
  induction' S using Finset.strongInductionOn with S ih
  · by_cases h : ∀ x ∈ S, ∃ y ∈ S, E x y
    · exact ⟨S,Subset.rfl,ne,h⟩
    push_neg at h
    obtain ⟨x,hx,none⟩ := h
    obtain ⟨y,hy,hyx⟩ := pred x hx
    have hy' : y ∈ S.erase x := mem_erase.mpr ⟨by rintro rfl; exact none _ hx hyx,hy⟩
    obtain ⟨T,hT,lT⟩ :=
      ih (S.erase x) (erase_ssubset hx) ⟨y,hy'⟩ (by
        intro a ha
        obtain ⟨b,hb,hba⟩ := pred a (erase_subset _ _ ha)
        exact ⟨b,mem_erase.mpr ⟨by rintro rfl; exact none _ (erase_subset _ _ ha) hba,hb⟩,hba⟩)
    exact ⟨T,hT.trans (erase_subset _ _),lT⟩

lemma oriented_live_card {E : Digraph} {S : Finset ℕ}
    (loopless : ∀ x ∈ S, ¬ E x x)
    (oriented : ∀ a ∈ S, ∀ b ∈ S, E a b → ¬ E b a)
    {T : Finset ℕ} (sub : T ⊆ S) (live : HasOut E T) : 3 ≤ T.card := by
  obtain ⟨a,ha⟩ := live.1
  obtain ⟨b,hb,hab⟩ := live.2 a ha
  obtain ⟨c,hc,hbc⟩ := live.2 b hb
  have ab : a ≠ b := by rintro rfl; exact loopless _ (sub ha) hab
  have bc : b ≠ c := by rintro rfl; exact loopless _ (sub hb) hbc
  have ac : a ≠ c := by rintro rfl; exact oriented a (sub ha) b (sub hb) hab hbc
  have h : ({a,b,c} : Finset ℕ) ⊆ T := by
    simp [insert_subset_iff,ha,hb,hc]
  simpa [ab,bc,ac] using card_le_card h

lemma count_arcs (E : Digraph) (S : Finset ℕ) :
    ∑ x ∈ S, (out E S x).card = ∑ y ∈ S, (inc E S y).card := by
  classical
  simp only [out,inc,card_filter]
  exact sum_comm

theorem unrooted (S : Finset ℕ) (ne : S.Nonempty) (D : Digraph)
    (noloop : ∀ x ∈ S, ¬ D x x) (three : ∀ x ∈ S, 3 ≤ (out D S x).card) :
    Pack D S := by
  classical
  induction S using Finset.strongInductionOn generalizing D
  · rename_i S ih
    by_contra bad
    have sub3 (x : ℕ) (hx : x ∈ S) : ∃ T ⊆ out D S x, T.card = 3 :=
      exists_subset_card_eq (three x hx)
    choose F Fsub Flen using sub3
    let E (x y : ℕ) : Prop := ∃ hx : x ∈ S, y ∈ F x hx
    have Eout (x : ℕ) (hx : x ∈ S) : out E S x = F x hx := by
      ext y
      simp only [mem_out,E]
      constructor
      · rintro ⟨_,h,m⟩
        exact m
      · intro hm
        exact ⟨(mem_out.mp (Fsub x hx hm)).1,hx,hm⟩
    have Ed (x y : ℕ) : E x y → D x y := by
      rintro ⟨hx,hm⟩
      exact (mem_out.mp (Fsub x hx hm)).2
    have Eloop (x : ℕ) (hx : x ∈ S) : ¬ E x x := fun h => noloop x hx (Ed x x h)
    have Ecard (x : ℕ) (hx : x ∈ S) : (out E S x).card = 3 := by rw [Eout x hx,Flen]
    have noPack : ¬ Pack E S := by
      rintro ⟨A,B,hA,hB,lA,lB,d⟩
      refine bad ⟨A,B,hA,hB,⟨lA.1,?_⟩,⟨lB.1,?_⟩,d⟩
      · intro x hx
        obtain ⟨y,hy,e⟩ := lA.2 x hx
        exact ⟨y,hy,Ed x y e⟩
      · intro x hx
        obtain ⟨y,hy,e⟩ := lB.2 x hx
        exact ⟨y,hy,Ed x y e⟩
    have oriented (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (ab : E a b) : ¬ E b a := by
      intro ba
      have hne : a ≠ b := by rintro rfl; exact Eloop _ ha ba
      let T : Finset ℕ := {a,b}
      have Ts : T ⊆ S := by simp [T,insert_subset_iff,ha,hb]
      have lc : HasOut E T := by
        refine ⟨⟨a,by simp [T]⟩,?_⟩
        intro x hx
        simp [T] at hx
        rcases hx with rfl|rfl
        · exact ⟨b,by simp [T],ab⟩
        · exact ⟨a,by simp [T],ba⟩
      have Ss : S \ T ⊆ S := sdiff_subset
      have e (x : ℕ) (hx : x ∈ S) : ∃ y ∈ S \ T, E x y := by
        by_contra! h
        have sub : out E S x ⊆ T := by
          intro y hy
          obtain ⟨hy,hxy⟩ := mem_out.mp hy
          by_contra hy'
          exact h y (mem_sdiff.mpr ⟨hy,hy'⟩) hxy
        have hh := card_le_card sub
        rw [Ecard _ hx] at hh
        simp [T,hne] at hh
      obtain ⟨x,hx⟩ := ne
      obtain ⟨y,hy,_⟩ := e x hx
      exact noPack ⟨T,S \ T,Ts,Ss,lc,⟨⟨y,hy⟩,fun z hz => e z (Ss hz)⟩,disjoint_sdiff⟩
    have in_nonempty (b : ℕ) (hb : b ∈ S) : (inc E S b).Nonempty := by
      by_contra hn
      have ne' : (S.erase b).Nonempty := by
        have hc : 3 ≤ S.card := (Ecard b hb).symm.le.trans (card_le_card fun _ h => (mem_out.mp h).1)
        rw [← card_pos,card_erase_of_mem hb]
        omega
      have same (x : ℕ) : out E (S.erase b) x = out E S x := by
        ext y
        simp only [mem_out,mem_erase]
        constructor
        · rintro ⟨⟨_,hy⟩,h⟩
          exact ⟨hy,h⟩
        · rintro ⟨hy,h⟩
          refine ⟨⟨?_,hy⟩,h⟩
          rintro rfl
          have hxs : x ∈ S := by obtain ⟨hx,_⟩ := h; exact hx
          exact hn ⟨x,mem_inc.mpr ⟨hxs,h⟩⟩
      obtain ⟨A,B,ha,hbb,la,lb,dd⟩ :=
        ih (S.erase b) (erase_ssubset hb) ne' E
          (fun x hx => Eloop x (erase_subset _ _ hx))
          (fun x hx => by rw [same,Ecard x (erase_subset _ _ hx)])
      exact noPack ⟨A,B,ha.trans (erase_subset _ _),hbb.trans (erase_subset _ _),la,lb,dd⟩
    have common (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (ab : E a b) :
        ∃ x ∈ S, E x a ∧ E x b := by
      by_contra! noc
      have abne : a ≠ b := by rintro rfl; exact Eloop _ ha ab
      let T := S.erase a
      have tb : b ∈ T := mem_erase.mpr ⟨abne.symm,hb⟩
      let E' (x y : ℕ) : Prop := E x y ∨ (y = b ∧ E x a)
      have loop (x : ℕ) (hx : x ∈ T) : ¬ E' x x := by
        rintro (h|⟨rfl,h⟩)
        · exact Eloop x (erase_subset _ _ hx) h
        · exact oriented a ha x (erase_subset _ _ hx) ab h
      have degree (x : ℕ) (hx : x ∈ T) : 3 ≤ (out E' T x).card := by
        let f (y : ℕ) := if y = a then b else y
        have inj : Set.InjOn f (out E S x) := by
          intro y hy z hz he
          have hya := (mem_out.mp hy).2
          have hza := (mem_out.mp hz).2
          simp only [f] at he
          split_ifs at he with h₁ h₂ h₃
          · exact h₁.trans h₂.symm
          · subst y; subst z
            exact (noc x (erase_subset _ _ hx) hya hza).elim
          · subst z; subst y
            exact (noc x (erase_subset _ _ hx) hza hya).elim
          · exact he
        have sub : (out E S x).image f ⊆ out E' T x := by
          intro w hw
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
          obtain ⟨hy,hey⟩ := mem_out.mp hy
          by_cases h : y = a
          · subst y
            exact mem_out.mpr ⟨by simpa [f] using tb,Or.inr ⟨by simp [f],hey⟩⟩
          · exact mem_out.mpr ⟨by simpa only [f,if_neg h] using (show y ∈ T from mem_erase.mpr ⟨h,hy⟩),
              Or.inl (by simpa [f,h] using hey)⟩
        have hh := card_le_card sub
        rwa [card_image_of_injOn inj,Ecard _ (erase_subset _ _ hx)] at hh
      obtain ⟨A,B,ha',hb',la,lb,d⟩ := ih T (erase_ssubset ha) ⟨b,tb⟩ E' loop degree
      let lift (U : Finset ℕ) := if b ∈ U then insert a U else U
      have hlift (U : Finset ℕ) (hU : U ⊆ T) (liv : HasOut E' U) :
          lift U ⊆ S ∧ HasOut E (lift U) := by
        have le : U ⊆ lift U := by intro x hx; by_cases h : b ∈ U <;> simp [lift,h,hx]
        refine ⟨?_,⟨liv.1.mono le,?_⟩⟩
        · intro x hx
          by_cases h : b ∈ U
          · simp [lift,h] at hx
            exact hx.elim (fun e => e ▸ ha) (fun e => erase_subset _ _ (hU e))
          · exact erase_subset _ _ (hU (by simpa [lift,h] using hx))
        · intro x hx
          have cases : x ∈ U ∨ (x = a ∧ b ∈ U) := by
            by_cases h : b ∈ U
            · simpa [lift,h,or_comm] using hx
            · simp [lift,h] at hx ⊢
              exact hx
          rcases cases with h|⟨rfl,h⟩
          · obtain ⟨y,hy,hy'⟩ := liv.2 x h
            rcases hy' with e|⟨rfl,e⟩
            · exact ⟨y,le hy,e⟩
            · exact ⟨a,by simp [lift,hy],e⟩
          · exact ⟨b,le h,ab⟩
      obtain ⟨hA,L1⟩ := hlift A ha' la
      obtain ⟨hB,L2⟩ := hlift B hb' lb
      refine noPack ⟨lift A,lift B,hA,hB,L1,L2,disjoint_left.mpr ?_⟩
      intro x hx hy
      by_cases hA : b ∈ A <;> by_cases hB : b ∈ B <;> simp [lift,hA,hB] at hx hy
      · exact disjoint_left.mp d hA hB
      · rcases hx with rfl|hx
        · exact (mem_erase.mp (hb' hy)).1 rfl
        · exact disjoint_left.mp d hx hy
      · rcases hy with rfl|hy
        · exact (mem_erase.mp (ha' hx)).1 rfl
        · exact disjoint_left.mp d hx hy
      · exact disjoint_left.mp d hx hy
    have inside (b : ℕ) (hb : b ∈ S) : ∃ C ⊆ inc E S b, HasOut E C := by
      apply incoming_support E _ (in_nonempty b hb)
      intro x hx
      obtain ⟨hx,ex⟩ := mem_inc.mp hx
      obtain ⟨y,hy,a,b⟩ := common x b hx hb ex
      exact ⟨y,mem_inc.mpr ⟨hy,b⟩,a⟩
    have subI (b : ℕ) : inc E S b ⊆ S := fun _ h => (mem_inc.mp h).1
    have ge (b : ℕ) (hb : b ∈ S) : 3 ≤ (inc E S b).card := by
      obtain ⟨C,sC,lC⟩ := inside b hb
      exact (oriented_live_card Eloop oriented (sC.trans (subI b)) lC).trans (card_le_card sC)
    have reg (b : ℕ) (hb : b ∈ S) : (inc E S b).card = 3 := by
      have eq := count_arcs E S
      have eq' : ∑ x ∈ S, (3 : ℕ) = ∑ x ∈ S, (inc E S x).card := by
        calc
          _ = ∑ x ∈ S, (out E S x).card := sum_congr rfl (fun x hx => (Ecard x hx).symm)
          _ = _ := eq
      have hge := sum_le_sum (s := S.erase b) (fun x hx => ge x (erase_subset _ _ hx))
      rw [← sum_erase_add _ _ hb,← sum_erase_add _ _ hb] at eq'
      exact Nat.le_antisymm (by omega) (ge b hb)
    obtain ⟨b,hb⟩ := ne
    obtain ⟨C,sC,lC⟩ := inside b hb
    have hC : C = inc E S b := eq_of_subset_of_card_le sC (by
      rw [reg b hb]
      exact oriented_live_card Eloop oriented (sC.trans (subI b)) lC)
    have left : HasOut E (S \ C) := by
      refine ⟨⟨b,mem_sdiff.mpr ⟨hb,?_⟩⟩,?_⟩
      · rw [hC]
        exact fun h => Eloop b hb (mem_inc.mp h).2
      · intro x hx
        have hS := (mem_sdiff.mp hx).1
        obtain ⟨A,sA,lA⟩ := inside x hS
        have nd : ¬ Disjoint C A :=
          fun d => noPack ⟨C,A,sC.trans (subI b),sA.trans (subI x),lC,lA,d⟩
        obtain ⟨z,hz,hz'⟩ : ∃ z ∈ C, z ∈ A := by
          by_contra! h
          exact nd (disjoint_left.mpr h)
        have az := (mem_inc.mp (sA hz')).2
        by_contra! h
        have ss : out E S x ⊆ C.erase z := by
          intro y hy
          obtain ⟨hy,e⟩ := mem_out.mp hy
          refine mem_erase.mpr ⟨?_,?_⟩
          · intro eq
            exact oriented z ((sC.trans (subI b)) hz) x hS az (eq ▸ e)
          · by_contra hy'
            exact h y (mem_sdiff.mpr ⟨hy,hy'⟩) e
        have cc := card_le_card ss
        rw [Ecard x hS,card_erase_of_mem hz,hC,reg b hb] at cc
        omega
    exact noPack ⟨C,S \ C,sC.trans (subI b),sdiff_subset,lC,left,disjoint_sdiff⟩


theorem attach {E : Digraph} {A B : Finset ℕ} (hA : HasOut E A) (hB : HasOut E B)
    (d : Disjoint A B) {s t : ℕ} (path : Relation.ReflTransGen E s t)
    (ht : t ∈ A ∨ t ∈ B) :
    ∃ P Q : Finset ℕ, s ∈ P ∧ HasOut E P ∧ HasOut E Q ∧ Disjoint P Q := by
  classical
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun x _ => ∃ P Q : Finset ℕ, x ∈ P ∧ HasOut E P ∧ HasOut E Q ∧ Disjoint P Q)
    path ?_ ?_
  · rcases ht with ha | hb
    · exact ⟨A, B, ha, hA, hB, d⟩
    · exact ⟨B, A, hb, hB, hA, d.symm⟩
  · intro x y hx _ h
    obtain ⟨P, Q, hy, hP, hQ, hD⟩ := h
    by_cases h : x ∈ Q
    · exact ⟨Q, P, h, hQ, hP, hD.symm⟩
    · refine ⟨insert x P, Q, mem_insert_self _ _, ⟨⟨_, mem_insert_self _ _⟩, ?_⟩,
        hQ, disjoint_insert_left.mpr ⟨h, hD⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨y, mem_insert_of_mem hy, hx⟩
      · obtain ⟨w, hw, he⟩ := hP.2 z hz
        exact ⟨w, mem_insert_of_mem hw, he⟩

theorem follow {E : Digraph} {P : Finset ℕ} {s : ℕ}
    (h : HasOut E P) (hs : s ∈ P) :
    ∃ f : ℕ → ℕ, f 0 = s ∧ (∀ i : ℕ, E (f i) (f (i+1))) ∧ ∀ i, f i ∈ P := by
  classical
  choose step spec using h.2
  let g (z : {z // z ∈ P}) : {z // z ∈ P} :=
    ⟨step z z.property, (spec z z.property).1⟩
  let w (i : ℕ) : {z // z ∈ P} := (g^[i]) ⟨s, hs⟩
  refine ⟨fun i => (w i).val, rfl, ?_, fun i => (w i).property⟩
  intro i
  change E (w i).val ((g^[i+1]) ⟨s, hs⟩).val
  rw [Function.iterate_succ_apply']
  exact (spec (w i) (w i).property).2

theorem result (N : List (List ℕ)) (s : ℕ)
    (bounds : ∀ w : ℕ, w < N.length → ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)
    (hs : s < N.length)
    (outlets : ∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
       x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧
      (∀ i : ℕ, (p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  let E : Digraph := fun x y => y ∈ N.getD x [] ∧ y ≠ x
  let S := Finset.range N.length
  have memS (w : ℕ) : w ∈ S ↔ w < N.length := Finset.mem_range
  have no (w : ℕ) (_ : w ∈ S) : ¬ E w w := fun h => h.2 rfl
  have degree (w : ℕ) (hw : w ∈ S) : 3 ≤ (out E S w).card := by
    have h := (memS w).mp hw
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, nx, ny, nz⟩ := outlets w h
    have sub : ({x,y,z} : Finset ℕ) ⊆ out E S w := by
      rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_out.mpr ⟨(memS x).mpr (bounds w h x hx), hx, nx⟩,
        mem_out.mpr ⟨(memS y).mpr (bounds w h y hy), hy, ny⟩,
        mem_out.mpr ⟨(memS z).mpr (bounds w h z hz), hz, nz⟩⟩
    simpa [hxy, hxz, hyz] using card_le_card sub
  have hS : S.Nonempty := ⟨s, (memS s).mpr hs⟩
  obtain ⟨A, B, _, _, hA, hB, hD⟩ := unrooted S hS E no degree
  have rooted : ∃ P Q : Finset ℕ, s ∈ P ∧ HasOut E P ∧ HasOut E Q ∧ Disjoint P Q := by
    by_cases h : ∃ t : ℕ, Relation.ReflTransGen E s t ∧ (t ∈ A ∨ t ∈ B)
    · obtain ⟨t, path, ht⟩ := h
      exact attach hA hB hD path ht
    · let P := S.filter (Relation.ReflTransGen E s)
      have start : s ∈ P := mem_filter.mpr ⟨(memS s).mpr hs, .refl⟩
      refine ⟨P, A, start, ⟨⟨_, start⟩, ?_⟩, hA, disjoint_left.mpr ?_⟩
      · intro x hx
        obtain ⟨hxS, path⟩ := mem_filter.mp hx
        have hxL := (memS x).mp hxS
        obtain ⟨y, _, _, hy, _, _, _, _, _, hne, _, _⟩ := outlets x hxL
        exact ⟨y, mem_filter.mpr ⟨(memS y).mpr (bounds x hxL y hy), path.tail ⟨hy, hne⟩⟩, hy, hne⟩
      · intro x hx ha
        exact h ⟨x, (mem_filter.mp hx).2, Or.inl ha⟩
  obtain ⟨P, Q, hp, hP, hQ, hPQ⟩ := rooted
  obtain ⟨t, ht⟩ := hQ.1
  obtain ⟨p, hp₀, hpedge, hpwhere⟩ := follow hP hp
  obtain ⟨q, _, hqedge, hqwhere⟩ := follow hQ ht
  exact ⟨p, q, hp₀, fun i => ⟨(hpedge i).1, (hqedge i).1⟩,
    fun i j eq => disjoint_left.mp hPQ (hpwhere i) (eq.symm ▸ hqwhere j)⟩

end PEqualNP.Outside.L_lib_28878_aux

theorem PEqualNP.Outside.L_lib_28878 :
    ∀ (N : List (List ℕ)) (s : ℕ),
  (∀ w : ℕ, w < N.length → ∀ y : ℕ, y ∈ N.getD w [] → y < N.length) →
  s < N.length →
  (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
  ∃ p q : ℕ → ℕ, p 0 = s ∧
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  exact PEqualNP.Outside.L_lib_28878_aux.result
