import WallBlack
import BastionCheck

/-! Before the first exit, the mirrored tape suffices. The first exit
at column 7 would also have a genuine continuation on fresh outer rows. -/
namespace LangtonsAnt.Oblique.Bastion
open WidthTen Mirror DiagonalStrip

structure Prefix (s : State) (X B : Int) (N : Nat) : Prop where
  east : X+6 < (run s N).pos.1
  bad : ¬ Bounded B (run s N)
  before : ∀ i, i < N → X-1 ≤ (run s i).pos.1 → Bounded B (run s i)

  post : ∀ b, Tape (X+1) B (run s N).board b → (run s N).pos.1 = X+7 →
    weight (run s N).pos-B = 11 → (run s N).dir = .east → fatal b = true → False

variable {s : State} {X B : Int} {N i : Nat}

theorem Prefix.after (h : Prefix s X B N) (hi : i ≤ N) :
    Prefix (run s i) X B (N-i) := by
  have he : run (run s i) (N-i) = run s N := by rw [←run_add, show i+(N-i)=N by omega]
  exact ⟨by rw [he]; exact h.east,by rw [he];exact h.bad,
    (fun j hj => by rw [←run_add];exact h.before _ (by omega)),by rw [he]; exact h.post⟩

theorem Prefix.room (h : Prefix s X B N) (hx : s.pos.1 ≤ X+1) : 2 < N := by
  have := h.east
  have := crossing_displacement s N
  omega

theorem Prefix.two (h : Prefix s X B N) (hx : s.pos.1 = X) (i : Nat) (hi : i≤2) :
    Bounded B (run s i) := by
  have := h.room (by omega)
  exact h.before i (by omega) (by have := crossing_displacement s i;omega)

/-- If the next state is inside then the exit has not been reached.
If it is outside, the wall test would have forbidden that location. -/
theorem Prefix.safe (h : Prefix s X B N) (hi : i ≤ N) {x H : Nat}
    (hx : (run s i).pos.1 = X+x) (hy : weight (run s i).pos-B = (H:Int)-1)
    (hc : outside H = true → x ≤ 6 ∨ i < N) : i < N ∧ ¬outside H = true := by
  have hm : ¬outside H = true := by
    intro hh
    have h6 := hc hh
    have ht : i < N := by
      by_cases he : i=N
      · rw [he] at hx; have := h.east; omega
      · omega
    have hb := h.before i ht (by omega)
    unfold Bounded at hb
    rw [outside_iff] at hh
    omega
  refine ⟨?_,hm⟩
  by_cases he : i=N
  · rw [he] at hy
    rw [outside_iff] at hm
    exact (h.bad (by unfold Bounded;omega)).elim
  · omega

def Back (s : State) (X B : Int) (N a z : Nat) (y : Int) : Prop :=
  ∃ j ≤ N, (run s j).pos.1=X ∧ (run s j).dir=.west ∧
    weight (run s j).pos-B=y ∧ ColMask X B (run s j).board a ∧
    Tape (X+1) B (run s j).board z

theorem returns {k a b x h : Nat} {e : Bool}
    (hg : Prefix s X B N) (hw : test k b x h e = true)
    (hu : ¬Stable B s) (ha : ColMask X B s.board a)
    (ht : Tracks X B s b x h e) (hd : x = 0 → e = false)
    (hc : replay k b x h e ≠ .timeout) :
    ∃ z y, replay k b x h e = .west z y ∧ Back s X B N a z y := by
  induction k using Nat.strongRecOn generalizing N s b x h e with
  | ind k ih =>
    have hs := ht.xpos
    rw [replay.eq_def] at hc ⊢
    dsimp only at hc ⊢
    rw [test.eq_def] at hw
    dsimp only at hw
    by_cases hx : 11 < x
    · rw [ite_eq_left hx] at hc
      exact False.elim (hc rfl)
    obtain ⟨hn,hh⟩ := hg.safe (i:=0) (Nat.zero_le _) ht.xpos ht.height (fun ho => by
      rw [ite_eq_left ho] at hw
      simp only [finish,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hw
      rcases hw with hx6|⟨⟨⟨hx7,hh12⟩,he⟩,hf⟩
      · exact .inl hx6
      · right
        by_cases hN : N=0
        · subst N
          exact (hg.post b ht.tape (by rw [run_zero,ht.xpos,hx7];rfl)
            (by rw [run_zero,ht.height,hh12];rfl)
            (by rw [run_zero,ht.facing,he];rfl) hf).elim
        · omega)
    rw [ite_eq_right hh] at hw
    rw [ite_eq_right hx,ite_eq_right hh] at hc ⊢
    by_cases hv : x = 0
    · rw [ite_eq_left (show (x == 0) = true by simp [hv])]
      refine ⟨_,_,rfl,0,Nat.zero_le _,?_,?_,ht.height,ha,ht.tape⟩
      · change s.pos.1 = X
        omega
      · change s.dir = .west
        rw [ht.facing,hd hv]
        rfl
    have hn' : ¬hit b x h e = true := by
      intro he
      exact hu ⟨0,(ht.seed (by omega) he).permanent⟩
    rw [ite_eq_right (show ¬(x == 0) = true by simp [hv])] at hw hc ⊢
    rw [ite_eq_right hn'] at hc ⊢
    cases k with
    | zero => exact False.elim (hc rfl)
    | succ k =>
      let m := middle b x h e
      let r := leaves b x h e
      obtain ⟨hp,hq,hstep⟩ := ht.pair (by omega) hh
      let next := replay k (writes b x h e) (shift x r) (shift m r) r
      change (if outside m then .wall else next) ≠ .timeout at hc
      change (if outside m then decide (x ≤ 6)
          else test k (writes b x h e) (shift x r) (shift m r) r) = true at hw
      obtain ⟨hn₂,hm⟩ := hg.safe (i:=1) hn hp hq (fun ho => by
        rw [ite_eq_left ho] at hw
        exact .inl (of_decide_eq_true hw))
      change ∃ z y, (if outside m then .wall else next) = .west z y ∧ _
      rw [ite_eq_right hm] at hw hc ⊢
      have hr : shift x r = 0 → r = false := by cases r <;> simp [shift]
      have ha' : ColMask X B (step s).board a := keep_column ha (by omega)
      have ha'' : ColMask X B (run s 2).board a := keep_column ha' (show (step s).pos.1 ≠ X by omega)
      obtain ⟨z,y,hout,j,hj,hr'⟩ := ih k (by omega) (hg.after (i:=2) hn₂) hw
        (mt (Stable.earlier 2) hu) ha'' (hstep hm) hr hc
      exact ⟨z,y,hout,2+j,by omega,by rw [run_add]; exact hr'⟩

end LangtonsAnt.Oblique.Bastion
