import BasinWharfReport
import BasinShelfReport

/-!
# The last two columns before a first east crossing

If the entry row is Y, the column two steps west has already been
queried at Y−1 or Y. For the south-to-east turn, initial whiteness of
the penultimate site forces a strictly earlier visit there. Every
earlier visit has a western neighbor, since X has not been reached.
-/
namespace LangtonsAnt.Basin.Flood
open Grid Spray Cape.Channel

variable {s : State} {N i j : Nat} {X y : Int}

theorem earlier (hs : s.pos.1<X-1) (hf : First s X (i+1))
    (ht : i+1≤N) (hj : j<i) (hp : (run s j).pos=(X-1,y)) : Hit s N (X-2) y := by
  have h₀ : j≠0 := by intro h;rw [h,run_zero] at hp;rw [hp] at hs;exact Int.lt_irrefl _ hs
  have ha : Gap.across s j<i+1 := by unfold Gap.across;split <;> omega
  have hu := hf.2 _ ha
  obtain ⟨_,_,h₁,h₂,_⟩ := Gap.neighbors s (by omega : 0<j)
  rw [hp] at h₁ h₂
  simp only [Gap.side] at h₁
  exact ⟨_,Nat.lt_of_lt_of_le ha ht,Prod.ext (by omega) h₂⟩

theorem approach (hs : s.pos.1<X-1) (hc : Clear s (X-1))
    (hf : First s X (i+1)) (ht : i+1≤N) :
    Hit s N (X-2) ((run s (i+1)).pos.2-1) ∨ Hit s N (X-2) (run s (i+1)).pos.2 := by
  have hi := first_entry (by omega : s.pos.1<X) hf
  have hp : (run s i).pos=(X-1,(run s (i+1)).pos.2) := hi.came
  have hi₀ : i≠0 := by intro h;have h₀ := congrArg Prod.fst hp;rw [h,run_zero] at h₀;dsimp at h₀;omega
  have ht₀ : turn (readColor s i) (run s i).dir=.east := hi.dir
  by_cases hb : readColor s i=true
  · right
    apply Classical.byContradiction
    intro hn
    have hu : Ripple.Fibre.Fresh s i := fun j hj h =>
      hn (earlier hs hf ht hj (h.trans hp))
    rw [Oblique.Clock.Ink.First.ink hu,hp,hc _ (Int.le_refl _)] at hb
    contradiction
  have hd : (run s i).dir=.north := by
    rw [Bool.eq_false_iff.mpr hb] at ht₀
    cases he : (run s i).dir <;> simp [he,turn,Direction.right] at ht₀ ⊢
  have hn := Gap.came s (by omega : 0<i)
  rw [hp,hd,move] at hn
  left
  apply earlier hs hf ht (by omega : i-1<i)
  simp only [Prod.mk.injEq] at hn ⊢
  exact Prod.ext (by omega) (by omega)

theorem pad (hs : s.pos.1<X-1) (hc : Clear s (X-1))
    (hf : First s X i) (ht : i≤N) :
    ∃ a, Hit s N (X-2) a ∧ (run s i).pos.2-1≤a ∧ a≤(run s i).pos.2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (first_entry (by omega : s.pos.1<X) hf).pos)
  rw [Nat.succ_eq_add_one] at hf ht ⊢
  rcases approach hs hc hf ht with h|h
  · exact ⟨_,h,by omega,by omega⟩
  exact ⟨_,h,by omega,by omega⟩

end LangtonsAnt.Basin.Flood
