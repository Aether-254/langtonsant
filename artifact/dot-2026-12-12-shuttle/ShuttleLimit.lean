import ShuttleWindow
import LoomDirection

/-!
# The exact threshold for recurrence and uniform finite-window bounds

Here w means the number of allowed columns (not the difference of
the two endpoints). The recurrent example requires an infinite
initial board. The failures of uniform crossing and duration bounds
already have finite-support witnesses.
-/
namespace LangtonsAnt.Shuttle

def Cols (w : Nat) (L : Int) (s : State) (n : Nat) :=
  ∀ k, k ≤ n → L ≤ (run s k).pos.1 ∧ (run s k).pos.1 < L+w

theorem narrow {w : Nat} {L : Int} {n : Nat} {s : State}
    (hw : w ≤ 4) (h : Cols w L s n) : Loom.Strip L s n := by
  intro k hk
  have := h k hk
  unfold Loom.Within
  omega

theorem wide {w : Nat} (hw : 5 ≤ w) (n : Nat) :
    Cols w 0 (stage n) (epoch n) := by
  intro k hk
  have hh := stage_box n k hk
  unfold Box at hh
  omega

theorem recurs_iff (w : Nat) :
    (∃ (s : State) (L : Int) (p : Point), (∀ n, Cols w L s n) ∧
      Recurrent (fun k => (run s k).pos) p) ↔ 5 ≤ w := by
  constructor
  · rintro ⟨s,L,p,h,hr⟩
    apply Nat.le_of_not_gt
    intro hw
    have hf : Loom.Forever s L := fun n => narrow (by omega) (h n) n (Nat.le_refl n)
    rcases Loom.escape hf with ha|ha
    · obtain ⟨T,hT⟩ := ha p.2
      obtain ⟨k,hk,hp⟩ := hr T
      have hh := hT k hk
      change (run s k).pos = p at hp
      rw [hp] at hh
      omega
    · obtain ⟨T,hT⟩ := ha p.2
      obtain ⟨k,hk,hp⟩ := hr T
      have hh := hT k hk
      change (run s k).pos = p at hp
      rw [hp] at hh
      omega
  · intro hw
    refine ⟨seed,0,(2,0),?_,recurrent⟩
    intro n k _
    have := five k
    omega

theorem first_cross {s : State} {n : Nat} (hs : 0 ≤ s.pos.2)
    (he : (run s n).pos.2 < 0) : 1 ≤ Loom.crossings 0 s n := by
  induction n generalizing s with
  | zero => rw [run_zero] at he;omega
  | succ n ih =>
    rw [Loom.crossings]
    by_cases h : Loom.Across 0 s
    · rw [ite_eq_left h];omega
    · rw [show n+1=1+n by omega,run_add] at he
      have hm : 0 ≤ (step s).pos.2 := by unfold Loom.Across at h;omega
      have hh := ih hm he
      omega

theorem two_cross {s : State} {n : Nat} (hs : 0 ≤ s.pos.2)
    (he : (run s (n+1)).pos=(2,0)) (hd : (run s (n+1)).dir=.north) :
    2 ≤ Loom.crossings 0 s (n+1) := by
  have hm : move (run s n).pos (run s (n+1)).dir=(2,0) := he
  rw [hd] at hm
  have hy : (run s n).pos.2 < 0 := by simp [move] at hm;omega
  have hh : Loom.Across 0 (run s n) := by
    refine Or.inl ⟨hy,?_⟩
    change 0 ≤ (run s (n+1)).pos.2
    rw [he]
    decide
  have hc := first_cross hs hy
  rw [Loom.crossings_succ,ite_eq_left hh]
  omega

theorem many (n : Nat) : 2*n ≤ Loom.crossings 0 (stage n) (epoch n) := by
  have ret : ∀ j, j ≤ n → (run (stage n) (epoch j)).pos=(2,0) ∧
      (run (stage n) (epoch j)).dir=.north := (finite_laps n).2.2
  suffices h : ∀ j, j ≤ n → 2*j ≤ Loom.crossings 0 (stage n) (epoch j) from h n (Nat.le_refl _)
  intro j hj
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hi := ih (by omega)
    obtain ⟨hp,hd⟩ := ret (j+1) hj
    have ht : epoch (j+1) = epoch j + ((55+16*j)+1) := by rw [epoch_succ];omega
    rw [ht,run_add] at hp hd
    have hh := two_cross (by rw [(ret j (by omega)).1];decide) hp hd
    rw [ht,Loom.crossings_add]
    omega

theorem bound_iff (w : Nat) :
    (∃ K : Nat, ∀ (s : State) (L Z : Int) (n : Nat), FiniteSupport s.board →
      Cols w L s n → Loom.crossings Z s n ≤ K) ↔ w ≤ 4 := by
  constructor
  · rintro ⟨K,h⟩
    apply Nat.le_of_not_gt
    intro hw
    have h₁ := h (stage (K+1)) 0 0 _ (stage_support _) (wide hw _)
    have h₂ := many (K+1)
    omega
  · exact fun hw => ⟨21,fun _ _ Z _ _ h => Loom.twenty_one (narrow hw h) Z⟩

theorem linear_iff (w : Nat) :
    (∃ C D : Nat, ∀ (s : State) (L A : Int) (n m : Nat), FiniteSupport s.board →
      Cols w L s n →
      (∀ k, k≤n → A ≤ (run s k).pos.2 ∧ (run s k).pos.2 ≤ A+m) →
      n ≤ C*m+D) ↔ w ≤ 4 := by
  constructor
  · rintro ⟨C,D,h⟩
    apply Nat.le_of_not_gt
    intro hw
    let q := C+D+1
    have hs := h (stage q) 0 (-(radius q:Int)) (epoch q) (2*radius q) (stage_support q)
      (wide hw q) (by
        intro k hk
        have hh := stage_box q k hk
        unfold Box at hh
        omega)
    have hh : C*(2*radius q) = 8*(C*q)+20*C := by
      rw [show 2*radius q=8*q+20 by unfold radius;omega,Nat.mul_add,
        Nat.mul_left_comm C 8,Nat.mul_comm C 20]
    rw [hh,epoch,Nat.mul_assoc] at hs
    have hc := Nat.mul_le_mul_right q (show C≤q by unfold q;omega)
    have hd : C+D<q := Nat.lt_succ_self _
    omega
  · intro hw
    refine ⟨42,1,?_⟩
    intro s L A n m _ h hy
    have := Loom.band (narrow hw h) hy
    omega

end LangtonsAnt.Shuttle
