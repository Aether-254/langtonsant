import BasinFlumePost

/-!
# The four-step high-square return in a finite prefix

This directly constructs Buoy.Turn. Its definition describes
only a local trace; no assumption about all future time enters.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

theorem Ledge.arms (a : Ledge s q x y n) (p : Touch s q x y i) (v : i<n+2) :
    (run s (arm q i)).pos=(x+1,sign q y) ∧
      (run s (leg q i)).pos=(x,sign q (y+1)) := by
  let d := (run s i).dir
  have hin : move (run s (i-1)).pos d=(x,sign q y) :=
    (Gap.came s (p.pos a.side)).symm.trans p
  have hout : (run s (i+1)).pos=move (x,sign q y) (turn (readColor s i) d) :=
    congrArg (fun z => move z (turn (readColor s i) d)) p
  obtain ⟨u,w⟩ := a.near p v
  rw [hout] at u w
  have hc := a.white p v
  cases q <;> simp only [arm,leg,Bool.false_eq_true,ite_false,ite_true,hout] <;>
    cases hd : d <;> simp [hd,hc,sign,turn,Direction.right,move,
      Prod.ext_iff] at hin u w ⊢ <;> omega

theorem elbow (u : Post s q x y n) (v : Post s q (x+1) (y-1) n)
    (p : Touch s q x y i) (t : i<n) : Turn s q x y i := by
  have hi := p.pos u.low.side
  have white := u.low.white p (by omega)
  obtain ⟨r,h⟩ := u.low.arms p (by omega)
  have hu : Touch s q x (y+1) (leg q i) := h
  have hv : Touch s q (x+1) (y-1+1) (arm q i) := by
    rw [show y-1+1=y by omega];exact r
  have su : South s q x y (leg q i) := by
    unfold South
    rw [show arm q (leg q i)=i by cases q <;> simp [arm,leg] <;> omega]
    exact p
  have sv : West s q (x+1) (y-1) (arm q i) := by
    unfold West
    rw [show x+1-1=x by omega,show y-1+1=y by omega,
      show leg q (arm q i)=i by cases q <;> simp [leg,arm] <;> omega]
    exact p
  have up : Pier.Hit s q x y (leg q i) false := ⟨hu,(u.localWhite hu (by cases q <;> simp [leg] <;> omega)) (.inl su)⟩
  have east : Pier.Hit s q (x+1) (y-1) (arm q i) false := ⟨hv,(v.localWhite hv (by cases q <;> simp [arm] <;> omega)) (.inr sv)⟩
  have h₁ := hu.pos u.low.side
  have h₂ := hv.pos v.low.side
  refine ⟨by cases q <;> simp [arm,leg] at h₁ h₂ <;> omega,p,white,up,east,?_⟩
  cases q
  · rcases v.white east with ⟨_,hr⟩|⟨hr,_⟩
    · exact False.elim (sv.no_right hr)
    unfold North at hr
    rw [show y-1+2=y+1 by omega,show arm false (arm false i)=i-2 by simp [arm];omega] at hr
    exact hr
  rcases u.white up with ⟨_,hr⟩|⟨hr,_⟩
  · unfold Right at hr
    rw [show leg true (leg true i)=i-2 by simp [leg];omega] at hr
    exact hr
  exact False.elim (su.no_north hr)

theorem Shelf.joints (a : Shelf s q A B r n) (l : A≤x) (h : x<B)
    (p : Touch s q x (r-x) i) (t : i<n) :
    Post s q x (r-x) n ∧ Post s q (x+1) (r-x-1) n := by
  have u := (a.base (x:=x) (by omega) (by omega)).mark p (by omega)
  refine ⟨a.post l (by omega) u,?_⟩
  rw [show r-x-1=r-(x+1) by omega]
  apply a.post (by omega) (by omega)
  cases q <;> simp [Mark,sign] at u ⊢ <;> omega

theorem Shelf.turn (a : Shelf s q A B r n) (l : A≤x) (h : x<B)
    (p : Touch s q x (r-x) i) (t : i<n) : Turn s q x (r-x) i := by
  obtain ⟨u,v⟩ := a.joints l h p t
  exact elbow u v p t

end LangtonsAnt.Basin.Flume
