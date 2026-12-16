import BasinCapeSplit

/-!
# Excursions between two successive cut crossings

The western dynamics are arbitrary between an exit and the first
following entry. The interval of western times is half open: it
contains the exit time and excludes the next eastern arrival.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid Cone Spray

def level (s : State) (Y : Int) (t : Nat) := (run s t).pos.2-Y

structure Exit (s : State) (X : Int) (t : Nat) : Prop where
  pos : 0<t
  here : (run s t).pos.1=X-1
  dir : (run s t).dir=.west

structure Enter (s : State) (X : Int) (j : Nat) : Prop where
  pos : 0<j
  here : (run s j).pos.1=X
  dir : (run s j).dir=.east

structure Trip (s : State) (X : Int) (t j : Nat) : Prop where
  out : Exit s X t
  back : Enter s X j
  later : t<j
  west : ∀ i, t≤i → i<j → (run s i).pos.1<X

variable {s : State} {X Y : Int} {N t j : Nat} {p : Point}

theorem Exit.came (h : Exit s X t) :
    (run s (t-1)).pos=(X,(run s t).pos.2) := by
  have hx := h.here
  have := Gap.came s h.pos
  rw [h.dir,move] at this
  apply Prod.ext <;> simp only [this] at hx ⊢ <;> first | rfl | omega

theorem Enter.came (h : Enter s X j) :
    (run s (j-1)).pos=(X-1,(run s j).pos.2) := by
  have hx := h.here
  have := Gap.came s h.pos
  rw [h.dir,move] at this
  apply Prod.ext <;> simp only [this] at hx ⊢ <;> first | rfl | omega

theorem first_entry (hs : s.pos.1<X) (hf : First s X t) : Enter s X t := by
  refine ⟨Nat.pos_of_ne_zero ?_,hf.1,Ford.first_heading hs hf⟩
  intro he
  have := hf.1
  rw [he,run_zero] at this
  omega

theorem Exit.channel (h : Exit s X t) (ht : t≤N) (he : X≤(run s N).pos.1) :
    ∃ j, j≤N ∧ Trip s X t j := by
  have hw : (run s t).pos.1<X := by have := h.here;omega
  have hu : X≤(run (run s t) (N-t)).pos.1 := by
    rwa [←run_add,show t+(N-t)=N by omega]
  obtain ⟨j,hj,hf⟩ := Spray.crossing hw hu
  have hb := first_entry hw hf
  have := hb.pos
  refine ⟨t+j,by omega,h,⟨by omega,by rw [run_add];exact hb.here,
    by rw [run_add];exact hb.dir⟩,by omega,?_⟩
  intro i hl hr
  have hi := hf.2 (i-t) (by omega)
  rwa [←run_add,show t+(i-t)=i by omega] at hi

theorem retain_board (hw : ∀ i, t≤i → i<j → (run s i).pos.1<X)
    (ht : t≤j) (hp : X≤p.1) : (run s t).board p=(run s j).board p := by
  induction j with
  | zero => rw [show t=0 by omega]
  | succ j ih =>
    by_cases h : t=j+1
    · rw [h]
    have hx := hw j (by omega) (by omega)
    have ne : p≠(run s j).pos := by intro he;rw [he] at hp;omega
    rw [run_succ,step]
    exact (ih (fun i h₁ h₂ => hw i h₁ (by omega)) (by omega)).trans (flip_other _ ne).symm

theorem Trip.retain (h : Trip s X t j) (hp : X≤p.1) :
    (run s t).board p=(run s j).board p :=
  retain_board h.west (Nat.le_of_lt h.later) hp

end LangtonsAnt.Basin.Cape.Channel
