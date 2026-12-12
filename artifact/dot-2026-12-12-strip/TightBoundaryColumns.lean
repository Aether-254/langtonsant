import BP163TightStrip
import DiagonalStripVisits

/-!
# Boundary hits in a minimal diagonal strip have bounded spatial gaps

The existing white-window barrier needs the layer bounds only locally:
west excursions affect neither the window mask nor the launch set. Under
confinement to a span-ten strip, omitting either boundary throughout a
padded window makes its adjacent vertical-arrival layer unavailable as
well. The window then has span eight and cannot be crossed.
-/

namespace LangtonsAnt.WhiteBarrier

open DiagonalStrip (x_step_bounds eastEntry_positions EscapesEast EscapesWest)

/-- West-side motion may leave the strip; bounds are needed only from
the column immediately before the window to the first column after it. -/
theorem confined_local {n : Nat} {X B : Int} {s : State} {good : Nat → Bool}
    {entry : List Int} (hn : n < 16) (hc : LaunchSafe n good entry)
    (hcover : Covers n B s entry) (hwest : s.pos.1 < X)
    (hwhite : ∀ p, InWindow n X B p → s.board p = false)
    (hstrip : ∀ t, X-1 ≤ (run s t).pos.1 → (run s t).pos.1 ≤ X+n →
      B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+n) :
    ∀ t, (run s t).pos.1 < X+n := by
  let West (u : State) : Prop :=
    u.pos.1 < X ∧ ∃ b, Agree n X B u.board b ∧ good b = true
  have hall : ∀ t, (run s t).pos.1 < X+n ∧
      (West (run s t) ∨ (X ≤ (run s t).pos.1 ∧ Inv n X B good (run s t))) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simpa using (show s.pos.1 < X+n by omega), Or.inl ⟨hwest,0,?_,hc.1⟩⟩
      intro p hp
      simp [hwhite p hp]
    | succ t ih =>
      have hxb := x_step_bounds s t
      have hentry (hd : (run s (t+1)).dir = .east)
          (hy : B ≤ weight (run s t).pos)
          (hy' : weight (run s (t+1)).pos ≤ B+n) :
          weight (run s (t+1)).pos - B ∈ entry := by
        have hi : weight (run s (t+1)).pos = weight (run s t).pos + 1 := by
          change weight (move (run s t).pos (run s (t+1)).dir) = _
          rw [hd,move_y]
          rfl
        have he := axisParity_run s (t+1)
        unfold axisParity at he
        rw [hd] at he
        exact hcover _ (by omega) hy' he
      rcases ih.2 with ⟨hx,b,hb,hg⟩ | ⟨hx,hinv⟩
      · by_cases hnx : (run s (t+1)).pos.1 < X
        · refine ⟨by omega, Or.inl ⟨hnx,b,?_,hg⟩⟩
          exact agree_left hb hx
        · have he := eastEntry_positions (cut := X-1) (s := s) (t := t) ⟨by omega,by omega⟩
          have hprev := hstrip t (by omega) (by omega)
          have hnext := hstrip (t+1) (by omega) (by omega)
          have han : Agree n X B (run s (t+1)).board b := agree_left hb hx
          obtain ⟨fuel,hf⟩ := hc.2 b hg _ (hentry he.2.2 hprev.1 hnext.2)
          have hx' : (run s (t+1)).pos.1 = X := by omega
          have hiv : Inv n X B good (run s (t+1)) := by
            refine ⟨b,fuel,han,?_⟩
            rw [hx',Int.sub_self,he.2.2]
            exact hf
          exact ⟨inv_bound hiv hnext,Or.inr ⟨by omega,hiv⟩⟩
      · have hp := ih.1
        have hprev := hstrip t (by omega) (by omega)
        have hnext := hstrip (t+1) (by omega) (by omega)
        have hiv := inv_step hn hc hinv hprev hnext (fun hd _ => hentry hd hprev.1 hnext.2)
        refine ⟨inv_bound hiv hnext,?_⟩
        by_cases hnx : (run s (t+1)).pos.1 < X
        · obtain ⟨b,fuel,hb,hcheck⟩ := hiv
          refine Or.inl ⟨hnx,b,hb,?_⟩
          change check n good fuel b ((run s (t+1)).pos.1-X)
            (weight (run s (t+1)).pos-B) (run s (t+1)).dir = true at hcheck
          exact check_west hcheck (by omega) (by omega)
        · exact Or.inr ⟨by omega,hiv⟩
  exact fun t => (hall t).1

theorem eight_blocks_local {s : State} {X B : Int}
    (hwest : s.pos.1 < X)
    (hwhite : ∀ p, InWindow 8 X B p → s.board p = false)
    (hstrip : ∀ t, X-1 ≤ (run s t).pos.1 → (run s t).pos.1 ≤ X+8 →
      B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+8) :
    ∀ t, (run s t).pos.1 < X+8 := by
  by_cases h : (B+1)%2 = axisParity s
  · apply confined_local (by decide) Eight.safe2 _ hwest hwhite hstrip
    intro y hlo hhi he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · apply confined_local (by decide) Eight.safe1 _ hwest hwhite hstrip
    intro y hlo hhi he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem lower_corner_color {p q : Point} {d : Direction} {black : Bool}
    (hmove : move p d = q) (hin : weight q ≤ weight p)
    (hout : weight q ≤ weight (move q (turn black d))) :
    black = !d.horizontal := by
  subst q
  cases d <;> cases black <;>
    simp_all [move,turn,weight,Direction.left,Direction.right,Direction.horizontal] <;> omega

private theorem forced_black_unvisited (s : State) (p : Point)
    (hwhite : s.board p = false) (hstart : s.pos ≠ p)
    (hblack : ∀ t, 0 < t → (run s t).pos = p → (run s t).board p = true) :
    ∀ t, (run s t).pos ≠ p := by
  have hw : ∀ t, (run s t).board p = false := by
    intro t
    induction t with
    | zero => exact hwhite
    | succ t ih =>
      have hn : p ≠ (run s t).pos := by
        intro ht
        by_cases hz : t = 0
        · subst t; exact hstart ht.symm
        · rw [hblack t (by omega) ht.symm] at ih
          contradiction
      change flip (run s t).board (run s t).pos p = false
      rwa [flip_other _ hn]
  intro t ht
  cases t with
  | zero => exact hstart ht
  | succ t =>
    have hc := hw (t+1)
    rw [hblack (t+1) (by omega) ht] at hc
    contradiction

/-- A virgin vertical-arrival extremal layer cannot be visited in the
inner columns, even when it is extremal only in a padded neighborhood. -/
private theorem local_vertical_guard (s : State) (X H : Int)
    (haxis : H%2 = axisParity s) (hstart : s.pos.1 < X-2)
    (hwhite : ∀ p : Point, X-2 ≤ p.1 → s.board p = false)
    (hside : (∀ t, X-2 ≤ (run s t).pos.1 → (run s t).pos.1 ≤ X+9 →
        weight (run s t).pos ≤ H) ∨
      (∀ t, X-2 ≤ (run s t).pos.1 → (run s t).pos.1 ≤ X+9 →
        H ≤ weight (run s t).pos))
    (t : Nat) (hlo : X-1 ≤ (run s t).pos.1) (hhi : (run s t).pos.1 ≤ X+8) :
    weight (run s t).pos ≠ H := by
  intro hwe
  let p := (run s t).pos
  have hw : weight p = H := hwe
  have hpl : X-1 ≤ p.1 := hlo
  have hph : p.1 ≤ X+8 := hhi
  refine forced_black_unvisited s p (hwhite p (by omega)) ?_ ?_ t rfl
  · intro h
    have hh := congrArg Prod.fst h
    omega
  · intro j hj hp
    cases j with
    | zero => omega
    | succ k =>
      have hxp := x_step_bounds s k
      have hxn := x_step_bounds s (k+1)
      have hx' : (run s (k+1)).pos.1 = p.1 := congrArg Prod.fst hp
      have haxis' := axisParity_run s (k+1)
      unfold axisParity at haxis'
      rw [hp,hw] at haxis'
      have hd : (run s (k+1)).dir.horizontal = false := by
        cases hv : (run s (k+1)).dir.horizontal
        · rfl
        · rw [hv] at haxis'
          change (H+1)%2 = axisParity s at haxis'
          omega
      have hm : move (run s k).pos (run s (k+1)).dir = p := hp
      have hn : (run s (k+1+1)).pos =
          move p (turn ((run s (k+1)).board p) (run s (k+1)).dir) := by
        change move (run s (k+1)).pos
          (turn ((run s (k+1)).board (run s (k+1)).pos) (run s (k+1)).dir) = _
        rw [hp]
      rcases hside with hside | hside
      · have hprev := hside k (by omega) (by omega)
        have hnext := hside (k+1+1) (by omega) (by omega)
        rw [hn] at hnext
        have hb := corner_color (black := (run s (k+1)).board p) hm (by omega) (by omega)
        simpa only [hd,Bool.not_false] using hb
      · have hprev := hside k (by omega) (by omega)
        have hnext := hside (k+1+1) (by omega) (by omega)
        rw [hn] at hnext
        have hb := lower_corner_color (black := (run s (k+1)).board p) hm (by omega) (by omega)
        simpa only [hd,Bool.not_false] using hb

/-- In the direction of escape, each boundary of a width-ten strip is
visited at least once in every sufficiently far block of 12 columns. -/
theorem tight_boundaries_in_east_blocks (s : State) (hf : FiniteSupport s.board) (B : Int)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+10)
    (heast : EscapesEast s) :
    ∃ A : Int, ∀ X : Int, A ≤ X →
      (∃ t, X-2 ≤ (run s t).pos.1 ∧ (run s t).pos.1 ≤ X+9 ∧ weight (run s t).pos = B) ∧
      (∃ t, X-2 ≤ (run s t).pos.1 ∧ (run s t).pos.1 ≤ X+9 ∧ weight (run s t).pos = B+10) := by
  obtain ⟨Y, hy, hwy⟩ := white_east hf
  refine ⟨Y+2, ?_⟩
  intro X hx
  have hw : ∀ p : Point, X-2 ≤ p.1 → s.board p = false := fun p hp => hwy p (by omega)
  have hpa := tight_strip_axis s hf B 0 (fun t _ => hs t)
  obtain ⟨t, ht⟩ := heast (X+8)
  have htoofar := ht t (Nat.le_refl _)
  constructor
  · apply Classical.byContradiction
    intro hno
    have hband (j : Nat) (hl : X-2 ≤ (run s j).pos.1) (hh : (run s j).pos.1 ≤ X+9) :
        B+1 ≤ weight (run s j).pos := by
      have h := (hs j).1
      have hn : weight (run s j).pos ≠ B := fun he => hno ⟨j,hl,hh,he⟩
      omega
    have hb := eight_blocks_local (s := s) (X := X) (B := B+2) (by omega)
      (fun p hp => hw p (by have := hp.1; omega)) (by
        intro j hjl hju
        have h₁ := hband j (by omega) (by omega)
        have h₂ := local_vertical_guard s X (B+1) hpa (by omega) hw
          (Or.inr hband) j hjl hju
        have h₃ := (hs j).2
        omega) t
    omega
  · apply Classical.byContradiction
    intro hno
    have hband (j : Nat) (hl : X-2 ≤ (run s j).pos.1) (hh : (run s j).pos.1 ≤ X+9) :
        weight (run s j).pos ≤ B+9 := by
      have h := (hs j).2
      have hn : weight (run s j).pos ≠ B+10 := fun he => hno ⟨j,hl,hh,he⟩
      omega
    have hpa' : (B+9)%2 = axisParity s := by omega
    have hb := eight_blocks_local (s := s) (X := X) (B := B) (by omega)
      (fun p hp => hw p (by have := hp.1; omega)) (by
        intro j hjl hju
        have h₁ := hband j (by omega) (by omega)
        have h₂ := local_vertical_guard s X (B+9) hpa' (by omega) hw
          (Or.inl hband) j hjl hju
        have h₃ := (hs j).1
        omega) t
    omega

#print axioms confined_local
#print axioms tight_boundaries_in_east_blocks

end LangtonsAnt.WhiteBarrier
