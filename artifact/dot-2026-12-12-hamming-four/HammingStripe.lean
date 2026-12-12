import HammingBall

/-!
# Pairing differences on stripes away from both heads

A generalization of the black-mark partner rule to arbitrary differences;
neither endpoint board needs to be white or finite on the stripe.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

private theorem isolated_sum (xs : List Point) (p : Point) (f : Point → Int)
    (hd : xs.Nodup) (hf : ∀ q, q ≠ p → f q = 0) :
    (xs.map f).sum = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.sum_cons,ih hn]
    by_cases he : x = p
    · subst x;simp [hx]
    · simp [hf x he,Ne.symm he]

private theorem ray_even (s : State) (b : Bool) {X : Int} (h : coord b s.pos ≠ X) :
    ray b X s % 2 = 0 := by
  by_cases hx : coord b s.pos < X
  · have := ray_before b X s hx;omega
  · have := ray_after b X s (by omega);omega

theorem stripe_pair (s : State) (n : Nat) (b : Bool) (p : Point)
    (ha : coord b s.pos ≠ coord b p) (hb : coord b (run s n).pos ≠ coord b p)
    (hp : s.board p ≠ (run s n).board p) :
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ s.board q ≠ (run s n).board q := by
  apply Classical.byContradiction
  intro h
  obtain ⟨xs,hd,hc⟩ := run_cover s n
  have hv := isolated_sum xs p (dye b (coord b p) s.board (run s n).board) hd (by
    intro q hq
    by_cases he : coord b q = coord b p
    · have hz : s.board q = (run s n).board q :=
        Classical.byContradiction fun hh => h ⟨q,hq,he,hh⟩
      simp [dye,change,hz]
    · simp [dye,delta,he])
  rw [ite_eq_left (hc p hp)] at hv
  have hodd : stripe b (coord b p) s.board (run s n).board xs % 2 = 1 := by
    rw [stripe,hv]
    rcases checkerSign_eq_one_or_neg_one p with hs | hs <;>
      cases hx : s.board p <;> cases hy : (run s n).board p <;>
      simp [dye,change,delta,hs,hx,hy] at hp ⊢
  have hs := stripe_run b (coord b p) s n hd hc
  have h₀ := ray_even s b ha
  have h₁ := ray_even (run s n) b hb
  omega

theorem stripe_pair_window (s : State) (i j : Nat) (b : Bool) (p : Point)
    (ha : coord b (run s i).pos ≠ coord b p) (hb : coord b (run s j).pos ≠ coord b p)
    (hp : (run s i).board p ≠ (run s j).board p) :
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ (run s i).board q ≠ (run s j).board q := by
  rcases Nat.le_total i j with hij | hji
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [run_add] at hb hp ⊢
    exact stripe_pair _ _ _ _ ha hb hp
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [run_add] at ha hp ⊢
    obtain ⟨q,hq,he,hd⟩ := stripe_pair _ _ _ _ hb ha (Ne.symm hp)
    exact ⟨q,hq,he,Ne.symm hd⟩

/-- Two different occupied stripes each with a partner need four
distinct discrepancies from the reference. -/
theorem pair_cost {s : State} {c : Board} {k : Nat} (h : Ball c k s)
    (b : Bool) (p q : Point) (hne : coord b p ≠ coord b q)
    (hp : s.board p ≠ c p) (hq : s.board q ≠ c q)
    (hp' : ∃ a, a ≠ p ∧ coord b a = coord b p ∧ s.board a ≠ c a)
    (hq' : ∃ a, a ≠ q ∧ coord b a = coord b q ∧ s.board a ≠ c a) : 4 ≤ k := by
  obtain ⟨xs,hl,hc⟩ := h
  obtain ⟨a,ha,hap,ha'⟩ := hp'
  obtain ⟨d,hd,hdq,hd'⟩ := hq'
  have hn : [a,p,d,q].Nodup := by
    have h₁ : a ≠ d := fun he => hne (hap.symm.trans ((congrArg (coord b) he).trans hdq))
    have h₂ : a ≠ q := fun he => hne (hap.symm.trans (congrArg (coord b) he))
    have h₃ : p ≠ d := fun he => hne ((congrArg (coord b) he).trans hdq)
    have h₄ : p ≠ q := fun he => hne (congrArg (coord b) he)
    simp [ha,hd,h₁,h₂,h₃,h₄]
  have hs : [a,p,d,q] ⊆ xs := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hc _ ha'
    · exact hc _ hp
    · exact hc _ hd'
    · exact hc _ hq
  exact Nat.le_trans (hn.length_le_of_subset hs) hl

end LangtonsAnt.Hamming
