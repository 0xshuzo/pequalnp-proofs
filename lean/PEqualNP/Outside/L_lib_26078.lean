import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26078_aux

private def lit (F : List (List ℕ)) (c p : ℕ) := (F.getD c []).getD p 0
private def var (F : List (List ℕ)) (c p : ℕ) := lit F c p / 2
private def value (F : List (List ℕ)) (A : ℕ → Bool) (c p : ℕ) :=
  A (var F c p) != (lit F c p % 2 == 1)

private def NAE (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :=
  ∃ p < (F.getD c []).length, ∃ q < (F.getD c []).length, value F A c p ≠ value F A c q

private theorem doubles (F : List (List ℕ))
    (hlen : ∀ c < F.length, 2 ≤ (F.getD c []).length)
    (hdis : ∀ c < F.length, ∀ p < (F.getD c []).length, ∀ q < p, var F c q ≠ var F c p)
    (hbad : ¬ ∃ A, ∀ c < F.length, NAE F A c)
    (hmin : ∀ c < F.length, ∃ A, ∀ d < F.length, d ≠ c → NAE F A d)
    (c p : ℕ) (hc : c < F.length) (hp : p < (F.getD c []).length) :
    ∃ d < F.length, d ≠ c ∧ ∃ q < (F.getD d []).length, var F d q = var F c p := by
  classical
  by_contra! h
  obtain ⟨A,hA⟩ := hmin c hc
  let q := if p=0 then 1 else 0
  have hq : q < (F.getD c []).length := by
    have := hlen c hc
    dsimp [q]
    split <;> omega
  have hne : var F c q ≠ var F c p := by
    dsimp [q]
    by_cases hp0 : p=0
    · subst p
      simp only [ite_true]
      exact Ne.symm (hdis c hc 1 hq 0 (by decide))
    · simp only [hp0,ite_false]
      exact hdis c hc p hp 0 (by omega)
  let B (v : ℕ) := if v = var F c p then (!value F A c q) != (lit F c p % 2 == 1) else A v
  have co (x s : Bool) : ((x != s) != s) = x := by cases x <;> cases s <;> decide
  apply hbad
  refine ⟨B,fun d hd => ?_⟩
  by_cases he : d = c
  · subst d
    refine ⟨p,hp,q,hq,?_⟩
    have h1 : value F B c p = !value F A c q := by
      change (B (var F c p) != (lit F c p % 2 == 1)) = !value F A c q
      unfold B
      rw [if_pos rfl,co]
    have h2 : value F B c q = value F A c q := by
      change (B (var F c q) != (lit F c q % 2 == 1)) = (A (var F c q) != (lit F c q % 2 == 1))
      simp only [B,if_neg hne]
    rw [h1,h2]
    cases value F A c q <;> decide
  · obtain ⟨a,ha,b,hb,hab⟩ := hA d hd he
    refine ⟨a,ha,b,hb,?_⟩
    simpa only [value,B,if_neg (h d hd he a ha),if_neg (h d hd he b hb)] using hab

private theorem ordering (a b c d : ℕ)
    (P : ℕ → Prop) (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (L : ℕ) (ha' : a < L) (hb' : b < L) (hc' : c < L) (hd' : d < L)
    (h : ∀ i j k l, i < j → j < k → k < l → l < L → ¬ (P i ∧ P j ∧ P k ∧ P l)) : False := by
  have hcard : ({a,b,c,d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab,hac,had]),
      Finset.card_insert_of_notMem (by simp [hbc,hbd]),Finset.card_insert_of_notMem (by simp [hcd])]
    simp
  let S : Finset ℕ := {a,b,c,d}
  let e (i : Fin 4) : ℕ := S.orderEmbOfFin hcard i
  have hs (i : Fin 4) : e i ∈ S := Finset.orderEmbOfFin_mem S hcard i
  have hall (i : Fin 4) : P (e i) ∧ e i < L := by
    have he := hs i
    dsimp [S] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he | he | he | he <;> rw [he] <;> tauto
  exact h _ _ _ _ ((S.orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 4) < 1))
    ((S.orderEmbOfFin hcard).strictMono (by decide : (1 : Fin 4) < 2))
    ((S.orderEmbOfFin hcard).strictMono (by decide : (2 : Fin 4) < 3))
    (hall 3).2 ⟨(hall 0).1,(hall 1).1,(hall 2).1,(hall 3).1⟩

end PEqualNP.Outside.L_lib_26078_aux

theorem PEqualNP.Outside.L_lib_26078 :
    ∀ (Cl Cp : List (List ℕ)) (n : ℕ) (g : ℕ → ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  let has : ℕ → ℕ → Prop := fun c v => ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v
  (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
  (∀ v c1 c2 c3 c4 : ℕ, c1 < c2 → c2 < c3 → c3 < c4 → c4 < Cl.length →
     ¬ (has c1 v ∧ has c2 v ∧ has c3 v ∧ has c4 v)) →
  minl Cl → n < Cl.length →
  ¬ (cutting Cp Cl g ∧ sq Cp ∧ bad Cp) := by
  open L_lib_26078_aux in
  intro Cl Cp n g naeL bad minl sq cutting has hshape hfour hmin hlt
  rintro ⟨⟨hlen,hmap⟩,⟨_,hocc⟩,hbad⟩
  have lens (c : ℕ) (hc : c < Cp.length) : (Cp.getD c []).length = (Cl.getD c []).length := by
    simpa only [List.length_map] using congrArg List.length (hmap c hc)
  have same (c p : ℕ) (hc : c < Cp.length) (hp : p < (Cp.getD c []).length) :
      g (var Cp c p) = var Cl c p ∧ lit Cp c p % 2 = lit Cl c p % 2 := by
    have hP : p < ((Cp.getD c []).map (fun l => 2*g (l/2)+l % 2)).length := by simpa
    have hC := hp.trans_eq (lens c hc)
    have h := congrArg (fun xs : List ℕ => xs.getD p 0) (hmap c hc)
    change ((Cp.getD c []).map (fun l => 2*g (l/2)+l % 2)).getD p 0 = (Cl.getD c []).getD p 0 at h
    rw [List.getD_eq_getElem _ _ hP,List.getElem_map,← List.getD_eq_getElem _ _ hp] at h
    change 2*g (var Cp c p) + lit Cp c p % 2 = lit Cl c p at h
    unfold var
    change g (var Cp c p) = lit Cl c p / 2 ∧ _
    omega
  have minCp : ∀ c < Cp.length, ∃ A, ∀ d < Cp.length, d ≠ c → NAE Cp A d := by
    intro c hc
    obtain ⟨A,hA⟩ := hmin c (hc.trans_eq hlen)
    refine ⟨A ∘ g,fun d hd he => ?_⟩
    obtain ⟨p,hp,q,hq,h⟩ := hA d (hd.trans_eq hlen) he
    have hp' : p < (Cp.getD d []).length := hp.trans_eq (lens d hd).symm
    have hq' : q < (Cp.getD d []).length := hq.trans_eq (lens d hd).symm
    refine ⟨p,hp',q,hq',?_⟩
    change (A (g (var Cp d p)) != (lit Cp d p % 2 == 1)) ≠ (A (g (var Cp d q)) != (lit Cp d q % 2 == 1))
    rw [(same d p hd hp').1,(same d q hd hq').1,(same d p hd hp').2,(same d q hd hq').2]
    exact h
  have disCp (c : ℕ) (hc : c < Cp.length) (p : ℕ) (hp : p < (Cp.getD c []).length) (q : ℕ) (hq : q < p) :
      var Cp c q ≠ var Cp c p := by
    have hdis := ((hshape c (hc.trans_eq hlen)).2 p (hp.trans_eq (lens c hc))).2 q hq
    intro e
    exact hdis ((same c q hc (hq.trans hp)).1.symm.trans ((congrArg g e).trans (same c p hc hp).1))
  have occurrences (x : ℕ) (hx : x < Cp.length) : ∃ a b, a < Cp.length ∧ b < Cp.length ∧ a ≠ b ∧
      (∃ p < (Cp.getD a []).length, var Cp a p = x) ∧ (∃ p < (Cp.getD b []).length, var Cp b p = x) := by
    obtain ⟨a,ha,p,hp,hpa⟩ := hocc x hx
    obtain ⟨b,hb,hne,q,hq,he⟩ := doubles Cp (fun c hc => (lens c hc).symm ▸ (hshape c (hc.trans_eq hlen)).1)
      disCp hbad minCp a p ha hp
    exact ⟨a,b,ha,hb,Ne.symm hne,⟨p,hp,hpa⟩,⟨q,hq,he.trans hpa⟩⟩
  have hbound (x : Fin Cp.length) : g x.val < n := by
    obtain ⟨c,hc,p,hp,h⟩ := hocc x.val x.isLt
    have he := (same c p hc hp).1
    change var Cp c p = x.val at h
    rw [h] at he
    exact he.trans_lt ((hshape c (hc.trans_eq hlen)).2 p (hp.trans_eq (lens c hc))).1
  let G (x : Fin Cp.length) : Fin n := ⟨g x.val,hbound x⟩
  have hG : Function.Injective G := by
    intro x y he
    by_contra hn
    have hne : x.val ≠ y.val := fun h => hn (Fin.ext h)
    have e : g x.val = g y.val := congrArg Fin.val he
    obtain ⟨a,b,ha,hb,hab,hax,hbx⟩ := occurrences x.val x.isLt
    obtain ⟨c,d,hc,hd,hcd,hcy,hdy⟩ := occurrences y.val y.isLt
    have apart (i j : ℕ) (hi : i < Cp.length)
        (hx : ∃ p < (Cp.getD i []).length, var Cp i p = x.val)
        (hy : ∃ q < (Cp.getD j []).length, var Cp j q = y.val) : i ≠ j := by
      intro h
      subst j
      obtain ⟨p,hp,hp'⟩ := hx
      obtain ⟨q,hq,hq'⟩ := hy
      have eq : var Cl i p = var Cl i q := by rw [← (same i p hi hp).1,← (same i q hi hq).1,hp',hq',e]
      rcases lt_trichotomy p q with hh | rfl | hh
      · exact (((hshape i (hi.trans_eq hlen)).2 q (hq.trans_eq (lens i hi))).2 p hh) eq
      · exact hne (hp'.symm.trans hq')
      · exact (((hshape i (hi.trans_eq hlen)).2 p (hp.trans_eq (lens i hi))).2 q hh) eq.symm
    have moved (i u : ℕ) (hi : i < Cp.length) (h : ∃ p < (Cp.getD i []).length, var Cp i p = u) :
        has i (g u) := by
      obtain ⟨p,hp,h⟩ := h
      exact ⟨p,hp.trans_eq (lens i hi),((same i p hi hp).1.symm.trans (congrArg g h))⟩
    exact ordering a b c d (fun i => has i (g x.val)) (moved a _ ha hax) (moved b _ hb hbx)
      (e.symm ▸ moved c _ hc hcy) (e.symm ▸ moved d _ hd hdy) hab
      (apart a c ha hax hcy) (apart a d ha hax hdy) (apart b c hb hbx hcy) (apart b d hb hbx hdy) hcd
      Cl.length (ha.trans_eq hlen) (hb.trans_eq hlen) (hc.trans_eq hlen) (hd.trans_eq hlen) (hfour (g x.val))
  have h := Fintype.card_le_of_injective G hG
  simp only [Fintype.card_fin,hlen] at h
  omega
