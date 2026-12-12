import ElevenEscape

/-!
# From checked returns to a lower bound of twelve east entries per cut

The cut argument uses arbitrary observation horizons. In particular,
it neither supposes that a return happens within a period nor distributes
east steps evenly among residue classes of cuts.
-/
namespace LangtonsAnt.Oblique.Eleven

def Checked := ∀ q wide, ∃ good, Safe q wide good

def entries (X : Int) (s : State) (t : Nat) :=
  (⟨false,false,X,0⟩ : Frame).count s t

def beyond (X : Int) (s : State) : Nat → Nat
  | 0 => 0
  | t+1 => beyond X s t + if (run s t).pos.1 < (run s (t+1)).pos.1 ∧
      X ≤ (run s (t+1)).pos.1 then 1 else 0

variable {X L : Int} {s : State} {q : Bool} {N : Nat}

theorem entries_next (X : Int) (s : State) (t : Nat) :
    entries X s (t+1) = entries X s t +
      if (run s t).pos.1 < X ∧ X ≤ (run s (t+1)).pos.1 then 1 else 0 :=
  Frame.tick _ _ _

theorem last_entries (h : ∀ t, N ≤ t → X ≤ (run s t).pos.1) (t : Nat) :
    entries X s t ≤ entries X s N := by
  by_cases he : t ≤ N
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
    clear h he
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [←Nat.add_assoc,entries_next]
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ t)
  clear he
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := h (N+k) (by omega)
    rw [←Nat.add_assoc,entries_next,ite_eq_right (by omega),Nat.add_zero]
    exact ih

theorem Checked.twelve (tab : Checked)
    (hs : ∀ t, L ≤ rank q (run s t).pos ∧ rank q (run s t).pos ≤ L+32)
    (h0 : s.pos.1 < X) (hw : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (he : ∀ t, N ≤ t → X ≤ (run s t).pos.1) : 12 ≤ entries X s N := by
  obtain ⟨F,hx,_,ha,hc⟩ := Frame.place q s X L hs
  obtain ⟨g,hg⟩ := tab F.q F.wide
  subst X
  by_cases h : entries F.X s N ≤ 11
  · exact (Frame.impossible hg ha hc (fun j => Nat.le_trans (last_entries he j) h)
      h0 hw ⟨N,he⟩).elim
  · omega

theorem xstep (s : State) (t : Nat) :
    (run s (t+1)).pos.1 ≤ (run s t).pos.1+1 ∧
    (run s t).pos.1-1 ≤ (run s (t+1)).pos.1 := by
  have h : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  rw [h]
  cases (run s (t+1)).dir <;> simp [move] <;> omega

theorem partition (X : Int) (s : State) (N : Nat) :
    beyond X s N = entries X s N + beyond (X+1) s N := by
  induction N with
  | zero => rfl
  | succ t ih =>
    have := xstep s t
    rw [beyond,entries_next,beyond,ih]
    split <;> split <;> split <;> omega

theorem Checked.many (tab : Checked)
    (hs : ∀ t, L ≤ rank q (run s t).pos ∧ rank q (run s t).pos ≤ L+32)
    (h0 : s.pos.1 < X) (hw : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (k : Nat) (he : ∀ t, N ≤ t → X+k ≤ (run s t).pos.1) :
    12*k ≤ beyond X s N := by
  induction k generalizing X with
  | zero => omega
  | succ k ih =>
    have he' (t : Nat) (ht : N ≤ t) := he t ht
    have h₁ := tab.twelve hs h0 hw (N := N) (fun t ht => by have := he' t ht; omega)
    have h₂ := ih (X := X+1) (by omega)
      (fun p hp => hw p (by omega)) (fun t ht => by have := he' t ht; omega)
    rw [partition]
    omega

def phase (s : State) : Int := if s.dir.horizontal then 1 else 0

theorem tick_budget (s : State) (X : Int) :
    4*(if s.pos.1 < (step s).pos.1 ∧ X ≤ (step s).pos.1 then (1:Int) else 0) +
      2*s.pos.1 + phase s ≤ 1 + 2*(step s).pos.1 + phase (step s) := by
  cases hd : s.dir <;> cases hb : s.board s.pos <;>
    simp [step,phase,hd,hb,turn,Direction.left,Direction.right,move,Direction.horizontal] <;>
    omega

theorem budget (s : State) (X : Int) (N : Nat) :
    4*(beyond X s N : Int) + 2*s.pos.1 + phase s ≤
      N + 2*(run s N).pos.1 + phase (run s N) := by
  induction N with
  | zero => simp [beyond]
  | succ t ih =>
    have h := tick_budget (run s t) X
    rw [beyond,run_succ]
    by_cases hh : (run s t).pos.1 < (step (run s t)).pos.1 ∧ X ≤ (step (run s t)).pos.1
    · rw [ite_eq_left hh] at h ⊢
      omega
    · rw [ite_eq_right hh] at h ⊢
      omega

end LangtonsAnt.Oblique.Eleven
