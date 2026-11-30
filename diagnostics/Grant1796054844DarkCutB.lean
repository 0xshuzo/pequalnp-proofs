import PEqualNP.Outside.L_meta_971

namespace Grant1796054844
open Finset PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {D : Dag} {G : Fin n → Fin n → Prop}

/-- Wires true on singleton x and false on a simultaneous background assignment. -/
def cut (D : Dag) (x : Fin n) (z : Fin n → Bool) : Finset Nat :=
  (carrierT n D {x}).filter (fun w => val D z w = false)

theorem memCut {x : Fin n} {z : Fin n → Bool} {w : Nat} :
    w ∈ cut D x z ↔ x ∈ supp n D w ∧ val D z w = false := by
  simp only [cut, Finset.mem_filter, sem_mem_carrier1]

theorem memExit {x : Fin n} {z : Fin n → Bool} {e : Nat × Bool} :
    e ∈ exitArcs n D (cut D x z) ↔
      e.1 < D.length ∧ src D e ∈ cut D x z ∧ n+e.1 ∉ cut D x z := by
  simp [exitArcs, arcs]

theorem predCut (hs : Strict n D) {x : Fin n} {z : Fin n → Bool} {j : Nat}
    (hj : j < D.length) (hc : n+j ∈ cut D x z) :
    opA D j ∈ cut D x z ∨ opB D j ∈ cut D x z := by
  obtain ⟨pos, off⟩ := memCut.mp hc
  rw [val_gate hs z j hj] at off
  cases h : tag D j
  · rw [sem_supp_or hs hj h, mem_union] at pos
    have ab : val D z (opA D j) = false ∧ val D z (opB D j) = false := by
      simpa [h, gop] using off
    exact pos.elim (fun a => Or.inl (memCut.mpr ⟨a,ab.1⟩))
      (fun b => Or.inr (memCut.mpr ⟨b,ab.2⟩))
  · rw [sem_supp_and hs hj h, mem_inter] at pos
    cases a : val D z (opA D j)
    · exact Or.inl (memCut.mpr ⟨pos.1,a⟩)
    · have b : val D z (opB D j) = false := by simpa [h, gop, a] using off
      exact Or.inr (memCut.mpr ⟨pos.2,b⟩)

/-- Reaching a wire true on both tests spends an OR exit independently of the AND exits. -/
theorem firstJoin (hs : Strict n D) {x : Fin n} {z : Fin n → Bool} (hz : z x = false)
    (joint : ∃ w, x ∈ supp n D w ∧ val D z w = true) :
    ∃ e ∈ exitArcs n D (cut D x z), tag D e.1 = false := by
  classical
  obtain ⟨pos,onVal⟩ := Nat.find_spec joint
  have earlier : ∀ u, u < Nat.find joint → ¬ (x ∈ supp n D u ∧ val D z u = true) :=
    fun u hu => Nat.find_min joint hu
  generalize Nat.find joint = w at pos onVal earlier
  have lim := sem_supp_lt pos
  have hn : n ≤ w := by
    by_contra hc
    have hw : w < n := by omega
    have eq : x = (⟨w, hw⟩ : Fin n) := by
      have sh : supp n D w = {⟨w,hw⟩} := supp_input D ⟨w,hw⟩
      simpa [sh] using pos
    rw [val_input D z w hw, ← eq, hz] at onVal
    contradiction
  obtain ⟨j,rfl⟩ : ∃ j, w = n+j := ⟨w-n,by omega⟩
  have hj : j < D.length := by omega
  obtain ⟨ha,hb,_⟩ := hs j hj
  have outside : n+j ∉ cut D x z := fun hc => by
    have bad := (memCut.mp hc).2
    rw [onVal] at bad
    contradiction
  cases ht : tag D j
  · rw [sem_supp_or hs hj ht, mem_union] at pos
    rcases pos with a | b
    · have off : val D z (opA D j) = false := by
        cases hv : val D z (opA D j)
        · rfl
        · exact (earlier _ ha ⟨a,hv⟩).elim
      exact ⟨(j,false),memExit.mpr ⟨hj,by simpa [src] using memCut.mpr ⟨a,off⟩,outside⟩,ht⟩
    · have off : val D z (opB D j) = false := by
        cases hv : val D z (opB D j)
        · rfl
        · exact (earlier _ hb ⟨b,hv⟩).elim
      exact ⟨(j,true),memExit.mpr ⟨hj,by simpa [src] using memCut.mpr ⟨b,off⟩,outside⟩,ht⟩
  · rw [sem_supp_and hs hj ht, mem_inter] at pos
    rw [val_gate hs z j hj, ht, gop_true] at onVal
    have both : val D z (opA D j) = true ∧ val D z (opB D j) = true := by
      simpa using onVal
    exact (earlier _ ha ⟨pos.1,both.1⟩).elim

/-- The bound on residual units uses only their singleton signatures. -/
def allowed (D : Dag) (b : Fin n → Nat) (x : Fin n) (z : Fin n → Bool) :=
  (residualUnits n D b).filter (fun u =>
    x ∈ supp n D u.1 ∧ ∀ y ∈ supp n D u.1, z y = false)

theorem price (graph : sem_Gr G) (h : StrictLive n D) (comp : sem_Comp n G D)
    (b : Fin n → Nat) (hb : PureBranch n D b) (x : Fin n) (z : Fin n → Bool) :
    (exitArcs n D (cut D x z)).card + (merges n D (cut D x z)).card ≤
      2 + (allowed D b x z).card := by
  classical
  have sub : cut D x z ⊆ carrierT n D {x} := fun _ hw => (mem_filter.mp hw).1
  have innerCut : cut D x z ⊆ inner n D := fun _ hw =>
    sb_carrierT_sub {x} (by rw [sem_supp_out graph comp]; simp) (sub hw)
  have head : sources n (cut D x z) ⊆ sources n (carrierT n D {x}) := by
    intro w hw
    obtain ⟨a,bh⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨sub a,bh⟩
  have headle := card_le_card head
  rw [sb_sources_carrierT,card_singleton] at headle
  have us : unitsOn n D (cut D x z) ⊆
      insert (⟨b x,0⟩ : Σ _ : Nat, Nat) (allowed D b x z) := by
    intro u hu
    obtain ⟨mem,kw⟩ := mem_filter.mp hu
    obtain ⟨xp,dark⟩ := memCut.mp kw
    by_cases hr : u ∈ reservedUnits n D b
    · apply mem_insert.mpr
      left
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
      change x ∈ supp n D (b v) at xp
      rw [(hb v hv).2,mem_singleton] at xp
      rw [xp]
    · apply mem_insert_of_mem
      apply mem_filter.mpr
      refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,⟨x,xp⟩⟩,hr⟩,xp,?_⟩
      intro y hy
      cases e : z y
      · rfl
      · have onVal := sem_val_of_supp h.1 hy e
        rw [dark] at onVal
        contradiction
  have usle := card_le_card us
  have ins := card_insert_le (⟨b x,0⟩ : Σ _ : Nat, Nat) (allowed D b x z)
  rw [card_unitsOn _ innerCut] at usle
  have flow := carrier_flow h _ innerCut (fun _ hj hk => predCut h.1 hj hk)
  omega

/-- A simultaneous background can remove several visible labels from the residual budget.
Every mixed semantic wire also spends one OR exit at its first appearance. -/
theorem darkConsumption (graph : sem_Gr G) (h : StrictLive n D) (comp : sem_Comp n G D)
    (b : Fin n → Nat) (hb : PureBranch n D b) (x : Fin n) (z : Fin n → Bool)
    (hz : z x = false) :
    let ws := (sem_W n D x).filter (fun e => val D z (src D e) = false)
    ws.card + (merges n D (cut D x z)).card +
      (if ∃ w ∈ Finset.range (n+D.length), x ∈ supp n D w ∧ val D z w = true then 1 else 0)
      ≤ 2 + (allowed D b x z).card := by
  classical
  dsimp only
  have bound := price graph h comp b hb x z
  let ws := (sem_W n D x).filter (fun e => val D z (src D e) = false)
  have sub : ws ⊆ exitArcs n D (cut D x z) := by
    intro e he
    obtain ⟨he,dark⟩ := mem_filter.mp he
    obtain ⟨hj,xs,xd⟩ := sem_mem_W.mp he
    exact memExit.mpr ⟨hj,memCut.mpr ⟨xs,dark⟩,fun goal => xd (memCut.mp goal).1⟩
  split_ifs with joint
  · obtain ⟨w,_,hw⟩ := joint
    obtain ⟨v,hv,ht⟩ := firstJoin h.1 hz ⟨w,hw⟩
    have diff : ws ⊆ (exitArcs n D (cut D x z)).erase v := by
      intro e he
      refine mem_erase.mpr ⟨?_,sub he⟩
      intro same
      subst e
      have op := sem_W_and h.1 (mem_filter.mp he).1
      rw [ht] at op
      contradiction
    have small := card_le_card diff
    rw [Finset.card_erase_of_mem hv] at small
    have nonzero := card_pos.mpr ⟨v,hv⟩
    change ws.card + _ + 1 ≤ _
    omega
  · have small := card_le_card sub
    change ws.card + _ + 0 ≤ _
    omega

end Grant1796054844
