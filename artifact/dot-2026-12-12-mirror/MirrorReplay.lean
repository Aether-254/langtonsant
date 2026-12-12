import MirrorSeed

namespace LangtonsAnt.Oblique.Mirror
open WidthTen

def Guard (X B : Int) (s : State) : Prop :=
  ∀ j, (∀ i < j, (run s i).pos.1 ≤ X+11) → X-1 ≤ (run s j).pos.1 → (run s j).pos.1 ≤ X+11 → Bounded B (run s j)

def Segment (X : Int) (s : State) (n : Nat) : Prop :=
  ∀ j < n, (run s j).pos.1 ≤ X+11

def Stable (B : Int) (s : State) : Prop :=
  ∃ t, ∀ j, Bounded B (run (run s t) j)

theorem Guard.run_from {X B : Int} {s : State} (h : Guard X B s) {n : Nat} (hs : Segment X s n) :
    Guard X B (run s n) := by
  intro j hj
  rw [← run_add]
  apply h
  intro i hi
  by_cases hlt : i < n
  · exact hs _ hlt
  · rw [show i = n+(i-n) by omega, run_add]
    exact hj _ (by omega)

theorem Stable.earlier {B : Int} {s : State} (n : Nat) (h : Stable B (run s n)) :
    Stable B s := by
  obtain ⟨t,ht⟩ := h
  exact ⟨n+t,by rw [run_add]; exact ht⟩

theorem Segment.append {X : Int} {s : State} {n m : Nat} (h : Segment X s n)
    (h' : Segment X (run s n) m) : Segment X s (n+m) := by
  intro j hj
  by_cases hlt : j < n
  · exact h _ hlt
  · rw [show j=n+(j-n) by omega, run_add]
    exact h' _ (by omega)

theorem segment_two {X : Int} {s : State} (h₀ : s.pos.1 ≤ X+11) (h₁ : (step s).pos.1 ≤ X+11) :
    Segment X s 2 := by
  intro j hj
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · exact h₀
  · exact h₁

def Returned (X B : Int) (s : State) (a z : Nat) (y : Int) : Prop :=
  ∃ n, Segment X s n ∧ (run s n).pos.1 = X ∧ (run s n).dir = .west ∧
    weight (run s n).pos-B = y ∧ ColMask X B (run s n).board a ∧
    Tape (X+1) B (run s n).board z

theorem Returned.earlier {X B : Int} {s : State} {a z n : Nat} {y : Int}
    (h : Segment X s n) (h' : Returned X B (run s n) a z y) : Returned X B s a z y := by
  obtain ⟨m,hm,hrest⟩ := h'
  refine ⟨n+m,h.append hm,?_⟩
  rw [run_add]
  exact hrest

/-- Inside an actual guarded strip a successful replay cannot hit a
wall. Either its seed makes the strip permanent, or there is an exact
return to the first column with the announced suffix and height. -/
theorem replay_sound {X B : Int} {s : State} {k a b x h : Nat} {e : Bool}
    (hg : Guard X B s) (hu : ¬Stable B s) (ha : ColMask X B s.board a)
    (ht : Tracks X B s b x h e) (hd : x = 0 → e = false)
    (hc : replay k b x h e ≠ .timeout) :
    ∃ z y, replay k b x h e = .west z y ∧ Returned X B s a z y := by
  induction k using Nat.strongRecOn generalizing s b x h e with
  | ind k ih =>
    have hs := ht.xpos
    rw [replay.eq_def] at hc ⊢
    dsimp only at hc ⊢
    by_cases hx : 11 < x
    · rw [ite_eq_left hx] at hc
      exact False.elim (hc rfl)
    have h₀ : Bounded B s := hg 0 (fun i hi => by omega) (show X-1 ≤ s.pos.1 by omega) (show s.pos.1 ≤ X+11 by omega)
    have h₁ := ht.height
    have hh : ¬outside h = true := by rw [outside_iff]; unfold Bounded at h₀; omega
    rw [ite_eq_right hx,ite_eq_right hh] at hc ⊢
    by_cases hv : x = 0
    · rw [ite_eq_left (show (x == 0) = true by simp [hv])]
      refine ⟨_,_,rfl,0,fun j hj => by omega,?_,?_,ht.height,ha,ht.tape⟩
      · change s.pos.1 = X
        omega
      · change s.dir = .west
        rw [ht.facing,hd hv]
        rfl
    have hn : ¬hit b x h e = true := by
      intro he
      exact hu ⟨0,(ht.seed (by omega) he).permanent⟩
    rw [ite_eq_right (show ¬(x == 0) = true by simp [hv]),ite_eq_right hn] at hc ⊢
    cases k with
    | zero => exact False.elim (hc rfl)
    | succ k =>
      let m := middle b x h e
      let r := leaves b x h e
      obtain ⟨hp,hw,hstep⟩ := ht.pair (by omega) hh
      have hs₂ := segment_two (s := s) (X := X) (by omega) (by omega)
      have h₂ : Bounded B (step s) := hg 1 (fun i hi => hs₂ i (by omega))
        (show X-1 ≤ (step s).pos.1 by omega) (show (step s).pos.1 ≤ X+11 by omega)
      have hm : ¬outside m = true := by
        rw [outside_iff]; unfold Bounded at h₂
        change weight (step s).pos-B = (m:Int)-1 at hw
        omega
      let next := replay k (writes b x h e) (shift x r) (shift m r) r
      change (if outside m then .wall else next) ≠ .timeout at hc
      change ∃ z y, (if outside m then .wall else next) = .west z y ∧ _
      rw [ite_eq_right hm] at hc ⊢
      have hr : shift x r = 0 → r = false := by cases r <;> simp [shift]
      have ha' : ColMask X B (step s).board a := keep_column ha (by omega)
      have ha'' : ColMask X B (run s 2).board a := keep_column ha' (show (step s).pos.1 ≠ X by omega)
      obtain ⟨z,y,hout,hret⟩ := ih k (by omega) (hg.run_from hs₂)
        (mt (Stable.earlier 2) hu) ha'' (hstep hm) hr hc
      exact ⟨z,y,hout,hret.earlier hs₂⟩

#print axioms replay_sound
end LangtonsAnt.Oblique.Mirror
