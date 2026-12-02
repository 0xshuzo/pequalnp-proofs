import PEqualNP.Outside.L_meta_9752

namespace PEqualNP.Outside.HeawoodPathPrice
open PEqualNP.Outside.L_meta_9752.Engine

theorem run_agrees {R : Type} {u goal n ws} (run : @Run R u goal n ws) {r t : R}
    (agree : ∀ w ∈ ws, w r = w t) : goal r = goal t := by
  induction run using Run.ind with
  | stop => exact agree _ (by simp)
  | perm p _ ih => exact ih (fun w hw => agree w (p.mem_iff.mp hw))
  | @two n a b rest op hd ka kb _ ih =>
    have ha := agree a (by simp)
    have hb := agree b (by simp)
    apply ih
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · unfold comb
      split_ifs <;> simp [combine,inv,ha,hb]
    · rcases mem_kept hw with rfl | hw
      · exact ha
      · rcases mem_kept hw with rfl | hw
        · exact hb
        · exact agree _ (by simp [hw])

theorem required {R : Type} {u goal n ws} (run : @Run R u goal n ws) {w : Wire R}
    {r t : R} (different : goal r ≠ goal t) (others : ∀ a ∈ ws, a ≠ w → a r = a t) : w ∈ ws := by
  by_contra absent
  apply different
  apply run_agrees run
  intro a ha
  exact others a ha (fun e => absent (e ▸ ha))

theorem priced {R S : Type} (rows : S → R) (ws : List (Wire R)) (pinned : Finset (Wire R))
    (inside : ∀ a ∈ pinned, a ∈ ws) (fixed : ∀ a ∈ pinned, Constant (restrictRows rows a)) :
    pinned.card ≤ mass (ws.map (restrictRows rows)) := by
  classical
  induction ws generalizing pinned with
  | nil =>
    have e : pinned = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact List.not_mem_nil (inside a ha)
    simp [e,mass]
  | cons w ws ih =>
    rw [List.map_cons,mass_cons]
    by_cases hw : w ∈ pinned
    · have h := ih (pinned.erase w) (fun a ha => (List.mem_cons.mp (inside a (Finset.mem_erase.mp ha).2)).resolve_left (Finset.mem_erase.mp ha).1) (fun a ha => fixed a (Finset.mem_erase.mp ha).2)
      have hc := Finset.card_erase_add_one hw
      have hwc := fixed w hw
      simp only [cost,if_pos hwc]
      omega
    · have h := ih pinned (fun a ha => (List.mem_cons.mp (inside a ha)).resolve_left (fun e => hw (e ▸ ha))) fixed
      omega

theorem price_after_prefix {R : Type} (rows : Row → R) {goal : Wire R} {n ws}
    (run : Run true goal n ws) (target : restrictRows rows goal = observe graph)
    (free : supply true (inputs.map observe) (ws.map (restrictRows rows)))
    (pinned : Finset (Wire R)) (inside : ∀ a ∈ pinned, a ∈ ws)
    (fixed : ∀ a ∈ pinned, Constant (restrictRows rows a)) : 17 + pinned.card ≤ n := by
  have low : Lower true inputs graph 17 := by
    have g : graphGoal 2047=graph := by decide +kernel
    have i : varsX 2047=inputs := by decide +kernel
    simpa only [Face,g,i] using h4063_17
  have nc : ¬Constant (restrictRows rows goal) := by
    rw [target]
    exact observe_proper graph_proper
  have h := projected_bound rows run nc (p:=0) Reach.start free (L:=17)
    (fun q b h1 h2 => low q b h1 (by rwa [←target]))
  have fee := priced rows ws pinned inside fixed
  omega
end PEqualNP.Outside.HeawoodPathPrice
