import BasinIsles

/-!
# A separate pair does not influence the four-height block

The remote pair carries a common, possibly black color. The gap on
either side of the four-point block is never queried. The table
needs to check only the core launch; the remote sites are not cut
off at any fixed distance.
-/
namespace LangtonsAnt.Basin

def AtPair (r : Int) (p : Point) := p=(0,r) ∨ p=(0,r+1)

instance (r : Int) (p : Point) : Decidable (AtPair r p) := by unfold AtPair;infer_instance

def Guard (r : Int) (a : Bool) (m : Nat) (b : Board) :=
  ∀ p : Point, 0≤p.1 → b p=if AtPair r p then a else tint m p

def Kept (X Y r : Int) (bank : List Nat) (b : Board) :=
  ∃ m∈bank, ∃ a, Guard r a m (view b X Y)

def quiet (bank : List Nat) : Nat → Nat → Point → Direction → Bool
  | 0, _, _, _ => false
  | k+1, m, p, d =>
    if p.1<0 then bank.contains m
    else if p.1=0 ∧ (p.2 = -1 ∨ p.2=4) then true
    else decide (Frame p ∧ (p.1=0 → 0≤p.2 ∧ p.2≤3)) &&
      let e := turn (m.testBit (slot p)) d
      quiet bank k (m ^^^ 2^slot p) (move p e) e

def Compatible (bank : List Nat) (a : Int) : Bool :=
  bank.contains 0 && bank.all fun m => (List.range 4).all fun i =>
    if (i:Int)%2=a then quiet bank 14 m (0,(i:Int)) .east else true

variable {s : State} {N t m f : Nat} {X Y r : Int} {a : Bool} {b : Board}
  {p q : Point} {d : Direction} {bank : List Nat}

theorem Guard.update (h : Guard r a m b) (hp : Frame p) (ho : ¬AtPair r p) :
    Guard r a (m ^^^ 2^slot p) (flip b p) := by
  have hu := Field.update (b:=tint m) (m:=m) (fun _ _ => rfl) hp
  intro q hq
  by_cases hs : AtPair r q
  · have hne : q≠p := fun he => ho (he ▸ hs)
    rw [flip_other _ hne,h q hq,ite_eq_left hs,ite_eq_left hs]
  · rw [flip,h q hq,ite_eq_right hs,ite_eq_right hs]
    exact hu q hq

theorem Log.save (h : Log s N X Y t p d b) (hw : p.1<0) (hm : m∈bank)
    (hg : Guard r a m b) :
    Return s N X (Kept X Y r bank) t := by
  refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,hm,a,?_⟩
  exact fun q hq => (h.ink q).trans (hg q hq)

theorem quiet_returns (he : X+9≤(run s N).pos.1)
    (ho : Apart r) (hs : Islands s N X Y r)
    (hk : quiet bank f m p d=true) (h : Log s N X Y t p d b) (hb : Guard r a m b) :
    Return s N X (Kept X Y r bank) t := by
  induction f generalizing t m p d b with
  | zero => simp [quiet] at hk
  | succ f ih =>
    rw [quiet] at hk
    split at hk
    · rename_i hw
      exact h.save hw (by simpa using hk) hb
    split at hk
    · rename_i hh
      have hv := hs _ (h.hit he hh.1)
      unfold Apart at ho
      omega
    rw [Bool.and_eq_true,decide_eq_true_eq] at hk
    have hm := hk.1.1
    have hz : ¬AtPair r p := by
      have := hk.1.2
      unfold Apart at ho
      intro ht
      rcases ht with rfl|rfl <;> simp at this <;> omega
    have hc : b p=m.testBit (slot p) := by
      rw [hb p hm.1,ite_eq_right hz,tint,ite_eq_left hm]
    obtain ⟨u,hu,ht,hw,hr⟩ := ih hk.2 (h.on he hc hm.2.1) (hb.update hm hz)
    exact ⟨u,by omega,ht,hw,hr⟩

end LangtonsAnt.Basin
