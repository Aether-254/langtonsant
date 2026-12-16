import RampSeed
import WallWhite

namespace LangtonsAnt.Oblique.Ramp
open WidthTen
open Mirror (shift keep_column)

structure Guard (p : Profile) (X B : Int) (s : State) : Prop where
  inner : Wall.Guarded X B 1 s
  range : ∀ j x, x ≤ p.reach → (run s j).pos.1 = X + (x:Nat) →
    B ≤ weight (run s j).pos ∧ weight (run s j).pos < B + roof p x

variable {X B : Int} {p : Profile} {s : State} {k a b x h : Nat} {e : Bool}

theorem Guard.after (hg : Guard p X B s) (n : Nat) : Guard p X B (run s n) := by
  refine ⟨hg.inner.after n,?_⟩
  intro j
  rw [←run_add]
  exact hg.range _

private theorem Guard.inside (hg : Guard p X B s) (hx : s.pos.1 = X+x)
    (hy : weight s.pos-B = (h:Int)-1) (hc : stop p x ≠ .timeout) :
    ¬outside p x h = true := by
  have hr : x ≤ p.reach := by
    by_cases ht : x ≤ p.reach
    · exact ht
    · exact (hc (ite_eq_right ht)).elim
  have hh : B ≤ weight s.pos ∧ weight s.pos < B + roof p x := hg.range 0 x hr hx
  simp only [outside,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

private theorem onTape (hh : ¬outside p x h = true) : ¬offTape h = true := by
  rw [offTape_iff]
  simp only [outside,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  have : roof p x ≤ 13 := by unfold roof; split <;> first | decide | split <;> decide
  omega

def Returned (o : Bool) (X B : Int) (s : State) (a z : Nat) (y : Int) : Prop :=
  ∃ n, (run s n).pos.1 = X ∧ (run s n).dir = .west ∧
    weight (run s n).pos-B = y ∧ ColMask X B (run s n).board a ∧
    Tape o (X+1) B (run s n).board z

/-- The guard is consulted exclusively on a wall branch. Outside its
reach, including in the middle of a pair, the checker returns timeout
instead of treating an unobserved bit as a geometric obstruction. -/
theorem replay_sound (hg : Guard p X B s) (hu : ¬Stable B s) (ha : ColMask X B s.board a)
    (ht : Tracks p.dark X B s b x h e) (hd : x = 0 → e = false)
    (hc : replay p k b x h e ≠ .timeout) :
    ∃ z y, replay p k b x h e = .west z y ∧ Returned p.dark X B s a z y := by
  induction k using Nat.strongRecOn generalizing s b x h e with
  | ind k ih =>
    have hs := ht.xpos
    rw [replay.eq_def] at hc ⊢
    dsimp only at hc ⊢
    by_cases hh : outside p x h = true
    · rw [ite_eq_left hh] at hc
      exact (hg.inside hs ht.height hc hh).elim
    rw [ite_eq_right hh] at hc ⊢
    by_cases hv : x = 0
    · rw [ite_eq_left (show (x == 0) = true by simp [hv])]
      refine ⟨_,_,rfl,0,?_,?_,ht.height,ha,ht.tape⟩
      · change s.pos.1 = X
        omega
      · change s.dir = .west
        rw [ht.facing,hd hv]
        rfl
    have hn : ¬hit p.dark b x h e = true := by
      intro he
      exact hu ⟨0,(ht.seed (by omega) he).permanent⟩
    rw [ite_eq_right (show ¬(x == 0) = true by simp [hv]),ite_eq_right hn] at hc ⊢
    cases k with
    | zero => exact (hc rfl).elim
    | succ k =>
      let m := mid p.dark b x h e
      let r := out p.dark b x h e
      obtain ⟨hp,hw,hstep⟩ := ht.pair (by omega) (onTape hh)
      let next := replay p k (bits p.dark b x h e) (shift x r) (shift m r) r
      change (if outside p x m then stop p x else next) ≠ .timeout at hc
      change ∃ z y, (if outside p x m then stop p x else next) = .west z y ∧ _
      by_cases hm : outside p x m = true
      · rw [ite_eq_left hm] at hc
        exact ((hg.after 1).inside hp hw hc hm).elim
      rw [ite_eq_right hm] at hc ⊢
      have hr : shift x r = 0 → r = false := by cases r <;> simp [shift]
      have ha' : ColMask X B (step s).board a := keep_column ha (by omega)
      have ha'' : ColMask X B (run s 2).board a := keep_column ha' (show (step s).pos.1 ≠ X by omega)
      obtain ⟨z,y,hout,n,hret⟩ := ih k (by omega) (hg.after 2)
        (mt (Stable.earlier 2) hu) ha'' (hstep (onTape hm)) hr hc
      exact ⟨z,y,hout,2+n,by rw [run_add]; exact hret⟩

#print axioms replay_sound
end LangtonsAnt.Oblique.Ramp
