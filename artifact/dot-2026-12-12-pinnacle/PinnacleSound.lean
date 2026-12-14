import PinnacleBits

namespace LangtonsAnt.Oblique.Pinnacle
open WidthTen Wall Mirror

theorem test_eq (k b x h : Nat) (e : Bool) :
    Pinnacle.test k b x h e =
      if outside h then decide (x ≤ 7)
      else if x == 0 then true
      else match k with
      | 0 => true
      | j+1 =>
        let m := mid false b x h e
        let r := out false b x h e
        if outside m then finish b x m
        else Pinnacle.test j (bits false b x h e) (shift x r) (shift m r) r := by
  cases k <;> rfl

variable {X B : Int} {s : State} {N k b x h : Nat} {e : Bool}

theorem Stop.no_wall (hg : Stop s X B N) (ht : Scene false X B s b x h e)
    (hc : Pinnacle.test k b x h e = true) : fly false k b x h e ≠ .wall := by
  intro hw
  induction k using Nat.strongRecOn generalizing N s b x h e with
  | ind k ih =>
    have hx := ht.xpos
    have hy := ht.height
    rw [Pinnacle.test_eq] at hc
    have hh : ¬outside h = true := by
      intro ho
      rw [ite_eq_left ho] at hc
      have h7 := of_decide_eq_true hc
      have hn : 0 < N := by
        by_cases h0 : N=0
        · rw [h0] at hg
          have : X+7 < s.pos.1 := hg.far
          omega
        · omega
      have hb : Bounded B s := hg.band 0 hn (by rw [run_zero]; omega)
      unfold Bounded at hb
      rw [outside_iff] at ho
      omega
    have hn : 0 < N := by
      by_cases h0 : N=0
      · rw [h0] at hg
        have hb : ¬Bounded B s := hg.bad
        unfold Bounded at hb
        rw [outside_iff] at hh
        omega
      · omega
    rw [fly_eq] at hw
    simp only [Bool.false_and,Bool.false_eq_true,hh,↓reduceIte] at hc hw
    by_cases hx₀ : (x == 0) = true
    · rw [ite_eq_left hx₀] at hw; contradiction
    rw [ite_eq_right hx₀] at hc hw
    split at hw
    · contradiction
    cases k with
    | zero => contradiction
    | succ k =>
      have h₀ : 0 < x := by simp only [beq_iff_eq] at hx₀; omega
      let m := mid false b x h e
      obtain ⟨hx',hh',hnxt⟩ := ht.pair h₀ hh
      dsimp only at hc hw
      have hm : ¬outside m = true := by
        intro ho
        rw [ite_eq_left ho] at hc
        have h1 : N=1 := by
          by_cases he : 1<N
          · have hb : Bounded B (step s) := hg.band 1 he (show X-1 ≤ (step s).pos.1 by omega)
            unfold Bounded at hb
            rw [outside_iff] at ho
            unfold m at ho
            omega
          · omega
        rw [h1] at hg
        have hfar : X+7 < (step s).pos.1 := hg.far
        simp only [finish,Bool.or_eq_true,Bool.and_eq_true,
          beq_iff_eq,decide_eq_true_eq] at hc
        rcases hc with h7|⟨⟨⟨h8,hm'⟩,hs⟩,htip⟩
        · omega
        exact clash hg ht (by omega) (by omega) hs (by simpa using htip)
      have hlt : 1 < N := by
        by_cases heq : N=1
        · rw [heq] at hg
          have hb : ¬Bounded B (step s) := hg.bad
          unfold Bounded at hb
          rw [outside_iff] at hm
          unfold m at hm
          omega
        · omega
      rw [ite_eq_right hm] at hc hw
      exact ih k (by omega) (hg.after (n:=2) (by omega)) (hnxt hm) hc hw

end LangtonsAnt.Oblique.Pinnacle
