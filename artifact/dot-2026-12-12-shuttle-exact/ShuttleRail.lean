import ShuttleWave

/-!
# Finite reserves for the five-column shuttle

Each complete lap consumes just one fresh pair of two-row blocks.
The tails beyond the two reserves remain arbitrary. This lets us
attach a certified highway below the last lower extension.
-/
namespace LangtonsAnt.Shuttle

def rail : Nat → Ray → Ray
  | 0,a => a
  | k+1,a => mask 20 ▻ mask 12 ▻ rail k a

def reserve : Nat → Ray → Ray
  | 0,a => a
  | k+1,a => mask 9 ▻ mask 23 ▻ reserve k a

def live (n : Nat) (a : Ray) := mask 10 ▻ mask 6 ▻ mask 17 ▻ reserve n a

variable {Y : Int} {v : Bool} {lo hi : Ray} {s : State} {n k : Nat}

theorem advance (h : Edge v Y lo (rail k (live (n+1) hi)) true 2 s) :
    ∃ t, Walk s t (26+8*k) ∧ Edge v Y lo (rail (k+1) (live n hi)) false 1 t := by
  induction k generalizing Y lo s with
  | zero =>
    rw [show 26+8*0=26 by decide]
    exact tip (hi:=reserve n hi) h
  | succ k ih =>
    rw [rail] at h
    obtain ⟨s1,w1,h1⟩ := h.rise (j:=1) (r':=mask 18) (by decide +kernel)
    obtain ⟨s2,w2,h2⟩ := h1.rise (j:=2) (r':=mask 10) (by decide +kernel)
    obtain ⟨s3,w3,h3⟩ := ih h2
    obtain ⟨s4,w4,h4⟩ := h3.fall (j:=2) (r':=mask 12) (by decide +kernel)
    obtain ⟨s5,w5,h5⟩ := h4.fall (j:=1) (r':=mask 20) (by decide +kernel)
    refine ⟨s5,?_,h5.at_height (by omega)⟩
    rw [show 26+8*(k+1) = 2+2+(26+8*k)+2+2 by omega]
    exact (((w1.join w2).join w3).join w4).join w5

def Ready (k n : Nat) (lo hi : Ray) (s : State) :=
  Edge false 0 (invert (mask 4 ▻ rail k (live n lo))) (rail k (live (n+1) hi)) true 2 s

theorem lap_finite (h : Ready k (n+1) lo hi s) :
    ∃ t, Walk s t (56+16*k) ∧ Ready (k+1) n lo hi t := by
  unfold Ready at h ⊢
  obtain ⟨s1,w1,h1⟩ := advance h
  have hr := h1.reverse
  rw [invert_twice] at hr
  have hr' : Edge true 0 (invert (rail (k+1) (live (n+1) hi)))
      (mask 4 ▻ rail k (live (n+1) lo)) true 1 s1 := hr
  obtain ⟨s2,w2,h2⟩ := hr'.rise (j:=2) (r':=mask 2) (by decide +kernel)
  obtain ⟨s3,w3,h3⟩ := advance h2
  obtain ⟨s4,w4,h4⟩ := h3.fall (j:=2) (r':=mask 4) (by decide +kernel)
  have he := (h4.at_height (Z:=0) (by decide)).reverse
  rw [invert_twice] at he
  refine ⟨s4,?_,he⟩
  rw [show 56+16*k = 26+8*k+2+(26+8*k)+2 by omega]
  exact ((w1.join w2).join w3).join w4

theorem lap_prefix (h : Ready 0 n lo hi s) (k m : Nat) (hc : k+m=n) :
    ∃ t, Walk s t (epoch k) ∧ Ready k m lo hi t := by
  induction k generalizing m with
  | zero =>
    have he : m=n := by omega
    subst m
    refine ⟨s,⟨rfl,?_⟩,h⟩
    intro j hj
    change j≤0 at hj
    rw [show j=0 by omega]
    change Inside s
    unfold Ready at h
    rw [Inside,h.pos]
    change (0:Int) ≤ 2 ∧ (2:Int) ≤ 4
    decide
  | succ k ih =>
    obtain ⟨s',w',h'⟩ := ih (m+1) (by omega)
    obtain ⟨t,w'',h''⟩ := lap_finite h'
    rw [epoch_succ]
    exact ⟨t,w'.join w'',h''⟩

theorem traverse (h : Edge v Y lo (rail k hi) true 2 s) :
    ∃ t a, Walk s t (4*k) ∧ Edge v (Y+2*k) a hi true 2 t := by
  induction k generalizing Y lo s with
  | zero =>
    rw [rail] at h
    refine ⟨s,lo,⟨rfl,?_⟩,h.at_height (by omega)⟩
    intro j hj
    rw [show j=0 by omega]
    change Inside s
    rw [Inside,h.pos]
    change (0:Int) ≤ 2 ∧ (2:Int) ≤ 4
    decide
  | succ k ih =>
    rw [rail] at h
    obtain ⟨s1,w1,h1⟩ := h.rise (j:=1) (r':=mask 18) (by decide +kernel)
    obtain ⟨s2,w2,h2⟩ := h1.rise (j:=2) (r':=mask 10) (by decide +kernel)
    obtain ⟨t,a,w3,h3⟩ := ih h2
    rw [show 4*(k+1) = 2+2+4*k by omega]
    exact ⟨t,a,(w1.join w2).join w3,h3.at_height (by omega)⟩

def stopRow (n : Nat) : Int := 2*n+3

theorem last_advance (h : Ready k 0 lo hi s) :
    ∃ t a, Walk s t (40+12*k) ∧ Edge true (stopRow k) a (mask 17 ▻ lo) true 4 t := by
  unfold Ready at h
  obtain ⟨s1,w1,h1⟩ := advance h
  have hr := h1.reverse
  rw [invert_twice] at hr
  have hr' : Edge true 0 (invert (rail (k+1) (live 0 hi)))
      (mask 4 ▻ rail k (live 0 lo)) true 1 s1 := hr
  obtain ⟨s2,w2,h2⟩ := hr'.rise (j:=2) (r':=mask 2) (by decide +kernel)
  obtain ⟨s3,a,w3,h3⟩ := traverse h2
  unfold live at h3
  obtain ⟨s4,w4,h4⟩ := first_ten h3
  obtain ⟨s5,w5,h5⟩ := h4.rise (j:=4) (r':=mask 10) (by decide +kernel)
  rw [show 40+12*k=26+8*k+2+4*k+10+2 by omega]
  exact ⟨s5,_,(((w1.join w2).join w3).join w4).join w5,
    h5.at_height (by unfold stopRow;omega)⟩

def splitTime (n : Nat) := epoch n + (40+12*n)

theorem at_exit (h : Ready 0 n lo hi s) :
    ∃ t a, Walk s t (splitTime n) ∧ Edge true (stopRow n) a (mask 17 ▻ lo) true 4 t := by
  obtain ⟨s1,w1,h1⟩ := lap_prefix h n 0 (by omega)
  obtain ⟨s2,a,w2,h2⟩ := last_advance h1
  exact ⟨s2,a,w1.join w2,h2⟩

end LangtonsAnt.Shuttle
