import BasinInletDie

/-!
# The two remote western hits are a forced four-pose return

A paired contact uses exactly one visit to each point, both
initially white. The lower sign goes from right to left; the
upper sign goes from left to right. Both exterior positions in
the return are one signed level higher.
-/
namespace LangtonsAnt.Basin.Inlet
open Reed Gulf Grid Cone
open Cape (Once arm leg)

def Turn (s : State) (q : Bool) (X y : Int) :=
  ∃ k : Nat,
    (run s k).pos=(X-(if q then 3 else 2),sign q (y+4)) ∧
    (run s (k+1)).pos=(X-(if q then 3 else 2),sign q (y+3)) ∧
    (run s (k+2)).pos=(X-(if q then 2 else 3),sign q (y+3)) ∧
    (run s (k+3)).pos=(X-(if q then 2 else 3),sign q (y+4)) ∧
    readColor s (k+1)=false ∧ readColor s (k+2)=false

variable {s : State} {w i : Nat} {q : Bool} {x a X y : Int}

theorem opposite (hi : 0<i) (hn : 0<arm q i)
    (hl : (run s i).pos=(X-3,sign q (y+3)))
    (hr : (run s (arm q i)).pos=(X-2,sign q (y+3)))
    (hc : readColor s (arm q i)=false) :
    (run s (arm q (arm q i))).pos=(X-2,sign q (y+4)) := by
  let j := arm q i
  let d := (run s j).dir
  have hin : move (run s (j-1)).pos d=(X-2,sign q (y+3)) := (Gap.came s hn).symm.trans hr
  have hout : (run s (j+1)).pos=move (X-2,sign q (y+3)) d.right := by
    change move (run s j).pos (turn (readColor s j) d)=_
    rw [show readColor s j=false from hc,show (run s j).pos=_ from hr]
    rfl
  cases q
  · change 0<i-1 at hn
    rw [show j+1=i by unfold j;simp [arm];omega,hl] at hout
    change (run s (j-1)).pos=(X-2,sign false (y+4))
    cases hd : d <;> simp [hd,move,sign,Direction.right,Prod.ext_iff] at hin hout ⊢ <;> omega
  rw [show j-1=i by unfold j;simp [arm],hl] at hin
  change (run s (j+1)).pos=(X-2,sign true (y+4))
  rw [hout]
  cases hd : d <;> simp [hd,move,sign,Direction.right,Prod.ext_iff] at hin ⊢ <;> omega

theorem turn_of_pair (hs : s.pos.1<X-3) (hc : Clear s (X-3)) (u : Skirt s q X y)
    (hp : At s q (X-3) (y+3)) (hr : Once s q (X-2) (y+3)) : Turn s q X y := by
  obtain ⟨i,hi,hl,hc'⟩ := first hp hs hc
  change readColor s i=false at hc'
  have below : ¬At s q (X-3) (y+3-1) := fun ht => by have := u.shelf (by omega) ht;omega
  have west : ¬At s q (X-3-1) (y+3) := fun ht => by have := u.close (by omega) ht;omega
  have hm := marked hp hs hc (.inl ⟨below,west⟩)
  obtain ⟨he,hv⟩ := Cape.legs hi hl hm below west
  rw [show X-3+1=X-2 by omega] at he
  rw [show y+3+1=y+4 by omega] at hv
  obtain ⟨j,hj,he',hw⟩ := first (s:=s) (q:=q) (x:=X-2) (y:=y+3)
    ⟨arm q i,he⟩ (by omega) (fun p hh => hc _ (by omega))
  rw [←hr _ _ he he'] at hj hw
  change readColor s (arm q i)=false at hw
  have hu := opposite hi hj hl he hw
  cases q
  · simp only [arm,leg,Bool.false_eq_true,ite_false] at he hv hj hw hu
    refine ⟨i-2,hu,?_⟩
    rw [show i-2+1=i-1 by omega,show i-2+2=i by omega,show i-2+3=i+1 by omega]
    exact ⟨he,hl,hv,hw,hc'⟩
  simp only [arm,leg,ite_true] at he hv hw hu
  refine ⟨i-1,hv,?_⟩
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega,show i-1+3=i+1+1 by omega]
  exact ⟨hl,he,hu,hc',hw⟩

end LangtonsAnt.Basin.Inlet
