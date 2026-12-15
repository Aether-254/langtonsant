import LangtonsAnt

/-!
# Quantitative finite-window truncation

This elementary coupling is kept independent of the chain and
recovery certificates. Truncate the starting board to a rectangular
box, not to a guessed time of last exit.
-/
namespace LangtonsAnt.Shuttle

def Box (r : Nat) (p : Point) :=
  0 ≤ p.1 ∧ p.1 ≤ 4 ∧ -(r:Int) ≤ p.2 ∧ p.2 ≤ r

instance (r : Nat) (p : Point) : Decidable (Box r p) := by unfold Box;infer_instance

def clip (s : State) (r : Nat) : State :=
  {s with board := fun p => if Box r p then s.board p else false}

def cells (r : Nat) : List Point :=
  (List.range (2*r+1)).flatMap fun (k : Nat) =>
    let y := (k:Int)-r
    [((0:Int),y),(1,y),(2,y),(3,y),(4,y)]

theorem cells_length (r : Nat) : (cells r).length = 10*r+5 := by
  have h : ∀ xs : List Nat,
      (xs.flatMap fun (k : Nat) =>
        let y := (k:Int)-r
        [((0:Int),y),(1,y),(2,y),(3,y),(4,y)]).length = 5*xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp
      omega
  unfold cells
  rw [h,List.length_range]
  omega

theorem mem_cells {r : Nat} {p : Point} (h : Box r p) : p ∈ cells r := by
  obtain ⟨x,y⟩ := p
  change 0 ≤ x ∧ x ≤ 4 ∧ -(r:Int) ≤ y ∧ y ≤ r at h
  let k := (y+r).toNat
  unfold cells
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_range.mpr (by unfold k;omega),?_⟩
  have hk : (k:Int)-r=y := by unfold k;omega
  simp [hk]
  omega

theorem clip_support (s : State) (r : Nat) :
    ∀ p, (clip s r).board p = true → p ∈ cells r := by
  intro p h
  unfold clip at h
  simp only at h
  split at h
  · exact mem_cells ‹_›
  · contradiction

theorem clip_same {s : State} {r n : Nat}
    (h : ∀ k, k<n → Box r (run s k).pos) :
    (run (clip s r) n).pos = (run s n).pos ∧
    (run (clip s r) n).dir = (run s n).dir ∧
    ∀ p, Box r p → (run (clip s r) n).board p = (run s n).board p := by
  induction n with
  | zero =>
    exact ⟨rfl,rfl,fun p hp => by simp [clip,hp]⟩
  | succ n ih =>
    obtain ⟨hp,hd,hb⟩ := ih (fun k hk => h k (by omega))
    have hc := hb _ (h n (by omega))
    simp only [run_succ,step,hp,hd,hc,true_and]
    intro p hx
    simp [flip,hb p hx]

theorem motion_one (s : State) :
    s.pos.2 - 1 ≤ (step s).pos.2 ∧ (step s).pos.2 ≤ s.pos.2 + 1 := by
  change s.pos.2 - 1 ≤ (move s.pos (step s).dir).2 ∧
    (move s.pos (step s).dir).2 ≤ s.pos.2 + 1
  cases (step s).dir <;> simp [move] <;> omega

theorem motion_two (s : State) :
    s.pos.2 - 1 ≤ (run s 2).pos.2 ∧ (run s 2).pos.2 ≤ s.pos.2 + 1 := by
  have hh : (step (step s)).dir.horizontal = !(step s).dir.horizontal := by
    change (turn ((step s).board (step s).pos) (step s).dir).horizontal = _
    cases (step s).dir <;> cases (step s).board (step s).pos <;> rfl
  change s.pos.2 - 1 ≤ (move (move s.pos (step s).dir) (step (step s)).dir).2 ∧
    (move (move s.pos (step s).dir) (step (step s)).dir).2 ≤ s.pos.2 + 1
  cases h₁ : (step s).dir <;> cases h₂ : (step (step s)).dir <;>
    simp [move,h₁,h₂,Direction.horizontal] at hh ⊢ <;> omega

theorem motion (s : State) (n : Nat) :
    2*s.pos.2 - n - 1 ≤ 2*(run s n).pos.2 ∧
    2*(run s n).pos.2 ≤ 2*s.pos.2 + n + 1 := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    match n with
    | 0 => rw [run_zero];omega
    | 1 =>
      have h := motion_one s
      change 2*s.pos.2 - (1:Nat) - 1 ≤ 2*(step s).pos.2 ∧
        2*(step s).pos.2 ≤ 2*s.pos.2 + (1:Nat) + 1
      omega
    | n+2 =>
      have hm := ih n (by omega) (run s 2)
      have h := motion_two s
      rw [show n+2=2+n by omega,run_add]
      omega

end LangtonsAnt.Shuttle
