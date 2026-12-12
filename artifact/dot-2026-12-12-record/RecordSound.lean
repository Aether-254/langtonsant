import RecordStop

namespace LangtonsAnt.Oblique.Record
open WidthTen Wall Mirror

theorem test_eq (k b x h : Nat) (e : Bool) :
    Record.test k b x h e =
      if x == 0 || 8 < x || outside h then true
      else match k with
      | 0 => true
      | j+1 =>
        let m := mid false b x h e
        let r := out false b x h e
        if outside m then x != 8
        else Record.test j (bits false b x h e) (shift x r) (shift m r) r := by
  cases k <;> rfl

variable {X B : Int} {s : State} {N k b x h : Nat} {e : Bool}

private theorem time_left (hg : Stop s X B N) (hd : s.dir.horizontal = true) : 0 < N := by
  cases N with
  | zero =>
    have hv : s.dir.horizontal = false := hg.vertical
    rw [hd] at hv
    contradiction
  | succ n => omega

theorem Stop.no_wall (hg : Stop s X B N) (ht : Scene false X B s b x h e)
    (hc : Record.test k b x h e = true) : fly false k b x h e ≠ .wall := by
  intro hw
  induction k using Nat.strongRecOn generalizing N s b x h e with
  | ind k ih =>
    have hn := time_left hg (by rw [ht.facing]; cases e <;> rfl)
    have hcap : s.pos.1 ≤ X+8 := hg.cap 0 hn
    have hx := ht.xpos
    have hy := ht.height
    have hb : Bounded B s := hg.band 0 hn (by rw [run_zero]; omega)
    unfold Bounded at hb
    have hh : ¬outside h = true := by rw [outside_iff]; omega
    rw [fly_eq] at hw
    simp only [Bool.false_and,Bool.false_eq_true,hh,↓reduceIte] at hw
    by_cases hx₀ : (x == 0) = true
    · rw [ite_eq_left hx₀] at hw; contradiction
    rw [ite_eq_right hx₀] at hw
    split at hw
    · contradiction
    have hx₁ : ¬8<x := by omega
    rw [Record.test_eq] at hc
    simp only [Bool.or_eq_true,decide_eq_true_eq,hx₀,hx₁,hh] at hc
    cases k with
    | zero => contradiction
    | succ k =>
      have hp : 0 < x := by simp only [beq_iff_eq] at hx₀; omega
      let m := mid false b x h e
      obtain ⟨hx',hh',hnxt⟩ := ht.pair hp hh
      dsimp only at hc hw
      have hm : ¬outside m = true := by
        intro ho
        rw [ite_eq_left ho] at hc
        have h8 : x ≠ 8 := by simpa using hc
        have hlt : 1 < N := by
          by_cases heq : N=1
          · rw [heq] at hg
            have : (step s).pos.1 = X+8 := hg.pos
            omega
          · omega
        have hb' : Bounded B (step s) := hg.band 1 hlt (show X-1 ≤ (step s).pos.1 by omega)
        unfold Bounded at hb'
        rw [outside_iff] at ho
        unfold m at ho
        omega
      have hlt : 1 < N := by
        by_cases heq : N=1
        · rw [heq] at hg
          have : weight (step s).pos = B+11 := hg.height
          rw [outside_iff] at hm
          unfold m at hm
          omega
        · omega
      rw [ite_eq_right hm] at hc hw
      exact ih k (by omega) (hg.after (n:=2) (by omega)) (hnxt hm) hc hw

end LangtonsAnt.Oblique.Record
