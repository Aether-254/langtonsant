import VentWindow

/-! The lower detour can reach level -4. Its upper stopping line
starts one column later if the second vent is still available. -/
namespace LangtonsAnt.Twelve.Energy.Vent
open Arc (original)
open WhiteBarrier (move_x move_y)
open Sill

variable {s : State} {X B : Int} {a : Board} {p : Point}
  {q z b t k : Nat}

def Tracks (X B : Int) (z : Nat) (a : Board) (b : Nat) : Prop :=
  ∀ p : Point, focus (p.1-X) (weight p-B) →
    a p = (original z (p.1-X) (weight p-B) ^^ b.testBit (addr (p.1-X) (weight p-B)))

theorem Tracks.bump (ha : Tracks X B z a b) (hp : focus (p.1-X) (weight p-B)) :
    Tracks X B z (flip a p) (b ^^^ (1 <<< addr (p.1-X) (weight p-B))) := by
  intro r hr
  have he : addr (p.1-X) (weight p-B) = addr (r.1-X) (weight r-B) ↔ r = p := by
    constructor
    · intro h
      unfold addr weight at h
      unfold focus weight at hp hr
      apply Prod.ext <;> omega
    · intro h; rw [h]
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : r=p
  · subst r; simp [ha p hp]
  · simp [flip_other _ h,mt he.mp h,ha r hr]

theorem tracks_zero (fresh : ∀ p : Point, X ≤ p.1 → s.board p=false)
    (past : ∀ j, j < t → X ≤ (run s j).pos.1 → B ≤ weight (run s j).pos) (hz : Tape (X+1) B (run s t).board z) :
    Tracks X B z (run s t).board 0 := by
  intro p hp
  have hx : X ≤ p.1 ∧ (X < p.1 ∨ weight p < B) := by
    unfold focus at hp; omega
  simp only [original,Nat.zero_testBit,Bool.xor_false]
  split
  · rw [show p.1-X-1=p.1-(X+1) by omega]
    exact hz p (by omega) (by omega) (by omega)
  · rw [Oblique.Tilt.untouched (s:=s) (p:=p) (t:=t) ?_,fresh p hx.1]
    intro j hj he
    have h := past j hj (by rw [he]; exact hx.1)
    rw [he] at h
    unfold focus at hp
    omega

variable {r : Item} {D : Int}

theorem no_scan (g : Zone s D X B r t) (ha : Tracks X B r.z (run s t).board b)
    (hk : scan (roof r) r.z k b ((run s t).pos.1-X) (weight (run s t).pos-B)
      (run s t).dir = true) : False := by
  induction k generalizing t b with
  | zero => contradiction
  | succ k ih =>
    have h : ¬((roof r:Int) ≤ (run s t).pos.1-X ∧ 12 < weight (run s t).pos-B) := by
      intro he
      have := g.high (Nat.le_refl _) (by omega)
      omega
    rw [scan,ite_eq_right h] at hk
    split at hk
    next hp =>
      apply ih (g.later (Nat.le_succ _)) (ha.bump hp)
      change scan _ _ k _ ((step (run s t)).pos.1-X) (weight (step (run s t)).pos-B)
        (step (run s t)).dir = true
      simp only [step,move_x,move_y,ha _ hp]
      rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
      rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
      exact hk
    next => contradiction

theorem Zone.no_retry (g : Zone s D X B r t) (f : Frame s X B t)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (hz : Tape (X+1) B (run s t).board r.z) :
    retry r (weight (run s t).pos-B) ≠ true := by
  intro h
  apply no_scan (k:=1024) g (tracks_zero (fun p hp => f.fresh p (by omega))
    (fun j hj hw => (f.guard j (by omega) (by omega)).1) hz)
  rw [hd,show (run s t).pos.1-X=1 by omega]
  exact h

#print axioms Zone.no_retry
end LangtonsAnt.Twelve.Energy.Vent
