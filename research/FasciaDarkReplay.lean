import FasciaDarkCheck
import FasciaReplay
import WallBlack

namespace LangtonsAnt.Oblique.Fascia.Dark
open WidthTen Mirror

variable {X B : Int} {s : State} {p : Point} {a b x h k : Nat} {e : Bool}

def Virgin (X B : Int) (q : Board) := Clear X B (fun p => !(q p))

theorem Virgin.keep {q : Board} (hc : Virgin X B q) (hp : p.1 ≤ X ∨ weight p ≤ B+10) :
    Virgin X B (flip q p) := by
  intro r h1 h2 h3 h4
  dsimp only
  rw [flip_other _ (by intro he; subst r; omega : r ≠ p)]
  exact hc r h1 h2 h3 h4

theorem restore_patch (ht : Tape (X+1) B s.board b) (hc : Virgin X B s.board) :
    Patch X B s.board (restore b) := by
  have ht' := patch ht hc
  intro p h1 h2 h3 h4
  have hi : address (p.1-X) (weight p-B+1) < 117 := by
    unfold address
    split <;> omega
  rw [restore,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,←ht' p h1 h2 h3 h4]
  simp [hi]

theorem test_eq (k b x h : Nat) (e : Bool) :
    test k b x h e =
      if outside h then decide (x ≤ 5) || follow true 120 (restore b) x h (hor e)
      else if x == 0 then true
      else match k with
      | 0 => true
      | j+1 =>
        let m := middle b x h e
        let r := leaves b x h e
        if outside m then false
        else test j (writes b x h e) (shift x r) (shift m r) r := by
  cases k <;> rfl

private theorem inside (hg : Fascia.Guard X B s true) (hv : Virgin X B s.board)
    (ht : Tracks X B s b x h e) (hs : test k b x h e = true) : ¬outside h = true := by
  intro ho
  rw [test_eq,ite_eq_left ho,Bool.or_eq_true,decide_eq_true_eq] at hs
  have hx := ht.xpos
  have hh := ht.height
  rcases hs with hl | hf
  · have h₀ : Bounded B s := hg.inner 0 (by rw [run_zero];omega)
      (show s.pos.1 ≤ X+5 by omega)
    rw [outside_iff] at ho
    unfold Bounded at h₀
    omega
  · apply impossible (f:=120) hg (restore_patch ht.tape hv)
    rw [ht.facing,show s.pos.1-X = x by omega,show weight s.pos-B+1 = h by omega]
    exact hf

/-- On ordinary west returns the reserve rows stay untouched. The
terminal contact proof is not used on this branch. -/
def Back (X B : Int) (s : State) (a z : Nat) (y : Int) : Prop :=
  ∃ j, Segment X s j ∧ (run s j).pos.1 = X ∧ (run s j).dir = .west ∧
    weight (run s j).pos-B = y ∧ ColMask X B (run s j).board a ∧
    Tape (X+1) B (run s j).board z ∧ Virgin X B (run s j).board

theorem returns (hg : Fascia.Guard X B s true) (hv : Virgin X B s.board)
    (hsafe : test k b x h e = true) (hu : ¬Stable B s)
    (ha : ColMask X B s.board a) (ht : Tracks X B s b x h e) (hd : x = 0 → e = false)
    (hc : replay k b x h e ≠ .timeout) :
    ∃ z y, replay k b x h e = .west z y ∧ Back X B s a z y := by
  induction k using Nat.strongRecOn generalizing s b x h e with
  | ind k ih =>
    have hs := ht.xpos
    have hy := ht.height
    have hh := inside hg hv ht hsafe
    rw [test_eq,ite_eq_right hh] at hsafe
    rw [replay.eq_def] at hc ⊢
    dsimp only at hc ⊢
    by_cases hx : 11 < x
    · rw [ite_eq_left hx] at hc
      exact False.elim (hc rfl)
    rw [ite_eq_right hx,ite_eq_right hh] at hc ⊢
    by_cases hz : x = 0
    · rw [ite_eq_left (show (x == 0) = true by simp [hz])]
      refine ⟨_,_,rfl,0,fun j hj => by omega,?_,?_,hy,ha,ht.tape,hv⟩
      · change s.pos.1 = X; omega
      · change s.dir = .west; rw [ht.facing,hd hz]; rfl
    have hn : ¬hit b x h e = true := by
      intro he
      exact hu ⟨0,(ht.seed (by omega) he).permanent⟩
    have hx' : ¬(x == 0) = true := by simp [hz]
    rw [ite_eq_right hx'] at hsafe
    rw [ite_eq_right hx',ite_eq_right hn] at hc ⊢
    cases k with
    | zero => exact False.elim (hc rfl)
    | succ k =>
      let m := middle b x h e
      let r := leaves b x h e
      obtain ⟨hp,hw,hstep⟩ := ht.pair (by omega) hh
      have hs₂ := segment_two (s:=s) (X:=X) (by omega) (by omega)
      let next := replay k (writes b x h e) (shift x r) (shift m r) r
      change (if outside m then .wall else next) ≠ .timeout at hc
      change (if outside m then false else test k (writes b x h e) (shift x r) (shift m r) r) = true at hsafe
      have hm : ¬outside m = true := by
        intro he
        rw [ite_eq_left he] at hsafe
        contradiction
      change ∃ z y, (if outside m then .wall else next) = .west z y ∧ _
      rw [ite_eq_right hm] at hc hsafe ⊢
      have hr : shift x r = 0 → r = false := by cases r <;> simp [shift]
      have ha' : ColMask X B (step s).board a := keep_column ha (by omega)
      have ha'' : ColMask X B (run s 2).board a :=
        keep_column ha' (show (step s).pos.1 ≠ X by omega)
      have hv' : Virgin X B (run s 2).board := by
        rw [outside_iff] at hh hm
        change weight (step s).pos-B = (m:Int)-1 at hw
        exact (hv.keep (p:=s.pos) (.inr (by omega))).keep (p:=(step s).pos) (.inr (by omega))
      obtain ⟨z,y,hout,j,hj,hret⟩ := ih k (by omega) (hg.after 2) hv' hsafe
        (mt (Stable.earlier 2) hu) ha'' (hstep hm) hr hc
      exact ⟨z,y,hout,2+j,hs₂.append hj,by rw [run_add];exact hret⟩

end LangtonsAnt.Oblique.Fascia.Dark
