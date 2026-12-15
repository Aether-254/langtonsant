import BasinGapRepeat

/-!
# First and last eastward entrances

After dropping any prefix an unbounded trajectory still crosses
every more easterly cut. Eastward entrances over the same vertical
predecessor or to the same horizontal destination have identical
ordered endpoint pairs.
-/
namespace LangtonsAnt.Basin.Gap
open Tier Spray Ford

variable {s : State} {A X : Int} {i j n : Nat}

theorem Unbounded_after (hu : Unbounded s) (n : Nat) : Unbounded (run s n) := by
  intro Y
  obtain ⟨t,ht⟩ := hu (max Y (s.pos.1+n))
  have hh := prefix_bound s t
  refine ⟨t-n,?_⟩
  rw [←run_add,show n+(t-n)=t by omega]
  omega

theorem arrival (hu : Unbounded s) (hw : (run s i).pos.1<X) :
    ∃ j, i<j ∧ (run s j).pos.1=X ∧ (run s j).dir=.east := by
  obtain ⟨n,hn⟩ := Unbounded_after hu i X
  obtain ⟨k,_,hk⟩ := Spray.crossing hw (by omega : X≤(run (run s i) n).pos.1)
  have ht : k≠0 := by
    intro h
    have := hk.1
    rw [h,run_zero] at this;omega
  refine ⟨i+k,by omega,?_⟩
  rw [run_add]
  exact ⟨hk.1,first_heading hw hk⟩

theorem prior (hi : 0<i) (hd : (run s i).dir=.east) :
    (run s (i-1)).pos.1=(run s i).pos.1-1 ∧
    (run s (i-1)).pos.2=(run s i).pos.2 ∧ axis s (i-1)=false := by
  have hh := came s hi
  rw [hd,move] at hh
  have ha := alternate s (i-1)
  rw [Nat.sub_add_cancel hi,axis,hd] at ha
  refine ⟨?_,?_,?_⟩
  · rw [hh];dsimp;omega
  · rw [hh]
  · cases h : axis s (i-1) <;> simp [h,Direction.horizontal] at ha ⊢

theorem Thin.repeat_east (h : Thin s A false) (hw : s.pos.1<X) (ha : A<X)
    (hi : (run s i).pos.1=X) (hj : (run s j).pos.1=X)
    (di : (run s i).dir=.east) (dj : (run s j).dir=.east) (hlt : i<j) :
    Sparse s X := by
  obtain ⟨ui,vi,ai⟩ := prior (later (s:=s) (i:=i) (by omega)) di
  obtain ⟨uj,vj,aj⟩ := prior (later (s:=s) (i:=j) (by omega)) dj
  have he := h (X-1) (by omega) (by omega : (run s (i-1)).pos.1=X-1)
    (by omega : (run s (j-1)).pos.1=X-1) ai aj
  have hy := congrArg Prod.snd he
  exact h.sparse hw ha hi (by unfold axis;rw [di];rfl) hlt
    (Prod.ext (hi.trans hj.symm) (by omega))

theorem Thin.repeat_exit (h : Thin s A true) (hw : s.pos.1<X) (ha : A<X)
    (hi : (run s i).pos.1=X+1) (hj : (run s j).pos.1=X+1)
    (di : (run s i).dir=.east) (dj : (run s j).dir=.east) (hlt : i<j) :
    Sparse s X := by
  have pi := later (s:=s) (i:=i) (by omega)
  obtain ⟨ui,vi,ai⟩ := prior pi di
  obtain ⟨uj,vj,aj⟩ := prior (later (s:=s) (i:=j) (by omega)) dj
  have he := h (X+1) (by omega) hi hj (by unfold axis;rw [di];rfl) (by unfold axis;rw [dj];rfl)
  have hy := congrArg Prod.snd he
  exact h.sparse hw ha (by omega : (run s (i-1)).pos.1=X) (by rw [ai];rfl)
    (by omega : i-1<j-1) (Prod.ext (by omega) (by omega))

end LangtonsAnt.Basin.Gap
