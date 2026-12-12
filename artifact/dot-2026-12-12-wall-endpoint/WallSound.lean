import WallScene

/-! The location test makes no claims except on the wall branch. -/
namespace LangtonsAnt.Oblique.Wall
open WidthTen Mirror

def Guarded (X B : Int) (cap : Nat) (s : State) :=
  ∀ i, X-1 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+cap →
    Bounded B (run s i)

theorem Guarded.after {X B : Int} {cap : Nat} {s : State}
    (hg : Guarded X B cap s) (n : Nat) : Guarded X B cap (run s n) := by
  intro j
  rw [← run_add]
  exact hg _

def fly (o : Bool) (k b x h : Nat) (e : Bool) :=
  if o then Mirror.replay k b x h e else goNat k b x h e

def seed (o : Bool) (b x h : Nat) (e : Bool) :=
  if o then hit b x h e else h == 3 && e && (b >>> (11*(x-1))) == seedBits

theorem fly_eq (o : Bool) (k b x h : Nat) (e : Bool) :
    fly o k b x h e =
      if o && decide (11 < x) then .timeout
      else if outside h then .wall
      else if x == 0 then .west b ((h:Int)-1)
      else if seed o b x h e then .seed
      else match k with
      | 0 => .timeout
      | j+1 =>
        let m := mid o b x h e
        let r := out o b x h e
        if outside m then .wall
        else fly o j (bits o b x h e) (shift x r) (shift m r) r := by
  cases o <;> cases k
  · rfl
  · rfl
  · simp only [Bool.true_and,decide_eq_true_eq]
    rfl
  · simp only [Bool.true_and,decide_eq_true_eq]
    rfl

theorem test_eq (o : Bool) (cap k b x h : Nat) (e : Bool) :
    test o cap k b x h e =
      if outside h then decide (x ≤ cap)
      else if x == 0 then true
      else match k with
      | 0 => true
      | j+1 =>
        let m := mid o b x h e
        let r := out o b x h e
        if outside m then decide (x ≤ cap)
        else test o cap j (bits o b x h e) (shift x r) (shift m r) r := by
  cases k <;> rfl

private theorem inside {X B : Int} {s : State} {cap x h : Nat} (hg : Guarded X B cap s)
    (hx : s.pos.1 = X+x) (hy : weight s.pos-B = (h:Int)-1)
    (hc : x ≤ cap) : ¬outside h = true := by
  have h₀ : Bounded B s := hg 0 (show X-1 ≤ s.pos.1 by omega)
    (show s.pos.1 ≤ X+cap by omega)
  rw [outside_iff]
  unfold Bounded at h₀
  omega

/-- Only the visited wall itself needs to be in the protected range.
Intermediate coordinates need not lie in the longitudinal window. -/
theorem no_wall {o : Bool} {X B : Int} {s : State} {cap k b x h : Nat} {e : Bool}
    (hg : Guarded X B cap s) (ht : Scene o X B s b x h e)
    (hc : test o cap k b x h e = true) : fly o k b x h e ≠ .wall := by
  intro hw
  induction k using Nat.strongRecOn generalizing s b x h e with
  | ind k ih =>
    rw [fly_eq] at hw
    rw [test_eq] at hc
    split at hw
    · contradiction
    by_cases hh : outside h = true
    · rw [ite_eq_left hh] at hc
      exact inside hg ht.xpos ht.height (of_decide_eq_true hc) hh
    rw [ite_eq_right hh] at hc hw
    by_cases hx : (x == 0) = true
    · rw [ite_eq_left hx] at hw
      contradiction
    rw [ite_eq_right hx] at hc hw
    split at hw
    · contradiction
    cases k with
    | zero => contradiction
    | succ k =>
      have hp : 0 < x := by simp only [beq_iff_eq] at hx; omega
      let m := mid o b x h e
      obtain ⟨hx',hh',hn⟩ := ht.pair hp hh
      dsimp only at hc hw
      by_cases hm : outside m = true
      · rw [ite_eq_left hm] at hc
        exact inside (hg.after 1) hx' hh' (of_decide_eq_true hc) hm
      rw [ite_eq_right hm] at hc hw
      exact ih k (by omega) (hg.after 2) (hn hm) hc hw

#print axioms no_wall
end LangtonsAnt.Oblique.Wall
