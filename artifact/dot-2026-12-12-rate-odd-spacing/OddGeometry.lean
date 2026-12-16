import OddScene
import OddWalk

/-!
# Window geometry and reachability of the next axis peak.
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

variable {q k a x y : Nat}

private theorem down_ok
    (hr : y≤a+1+(k-1)/2) (hx : a≤x) (hy : a+1≤y) (hk : k=q → x=a) :
    down q k a x y=true := by
  unfold down;dsimp only
  simp only [Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,Nat.beq_eq]
  exact ⟨⟨⟨hr,hx⟩,hy⟩,Classical.or_iff_not_imp_left.mpr
      (fun hh => hk (Classical.not_not.mp hh))⟩

private theorem across_ok
    (hr : x≤a+(k-1)/2) (hx : a≤x) (hy : a≤y) (hk : k=q → y=a) :
    across q k a x y=true := by
  unfold across
  simp only [Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,Nat.beq_eq]
  exact ⟨⟨⟨hr,hx⟩,hy⟩,Classical.or_iff_not_imp_left.mpr
      (fun hh => hk (Classical.not_not.mp hh))⟩

private theorem normalize {n : Nat} (hx : x<64) :
    gate q n (slot x y) =
      if n≤q then down q n 1 x y
      else if n≤2*q then across q (n-q) 2 x y
      else if n≤3*q then down q (n-2*q) 2 x y
      else if n≤4*q then across q (n-3*q) 3 x y
      else down q (n-4*q) 3 x y := by
  have h₀ : Nat.mod (slot x y) 64=x := by change (64*y+x)%64=x;omega
  have h₁ : Nat.div (slot x y) 64=y := by change (64*y+x)/64=y;omega
  unfold gate;dsimp only
  simp only [h₀,h₁,Bool.cond_eq_ite,Nat.ble_eq]
  rfl

variable {s : State} {X Y : Int} {i : Nat}

private theorem Scene.arrivals (h : Scene q s X Y) :
    (run s 0).pos.1=X ∧ (run s q).pos.2=Y-1 ∧
    (run s (2*q)).pos.1=X+1 ∧ (run s (3*q)).pos.2=Y-2 ∧
    (run s (4*q)).pos.1=X+2 ∧ (run s (5*q)).pos.2=Y-3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [←Nat.mul_zero (2*q),h.at_right _ (by decide)];simp
  · simpa using h.at_bottom 0 (by decide)
  · simpa using h.at_right 1 (by decide)
  · rw [show 3*q=2*q*1+q by omega,h.at_bottom _ (by decide)];rfl
  · rw [show 4*q=2*q*2 by omega,h.at_right _ (by decide)];rfl
  · rw [show 5*q=2*q*2+q by omega,h.at_bottom _ (by decide)];rfl

private theorem Scene.walls (h : Scene q s X Y) (hq : 0<q) :
    let x := (run s i).pos.1
    let y := (run s i).pos.2
    (i<q → x≤X ∧ Y≤y) ∧
    (q≤i → i<2*q → x≤X ∧ Y-1≤y) ∧
    (2*q≤i → i<3*q → x≤X+1 ∧ Y-1≤y) ∧
    (3*q≤i → i<4*q → x≤X+1 ∧ Y-2≤y) ∧
    (4*q≤i → i<5*q → x≤X+2 ∧ Y-2≤y) ∧
    (i=5*q → x≤X+2 ∧ Y-3≤y) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h₁
    have hw := h.wall 0 (by decide) (i-0*q) (by omega) (by omega)
    rw [Nat.mul_comm q 0,show 0*q+(i-0*q)=i by omega] at hw
    omega
  · intro h₁ h₂
    have hw := h.wall 1 (by decide) (i-1*q) (by omega) (by omega)
    rw [Nat.mul_comm q 1,show 1*q+(i-1*q)=i by omega] at hw
    omega
  · intro h₁ h₂
    have hw := h.wall 2 (by decide) (i-2*q) (by omega) (by omega)
    rw [Nat.mul_comm q 2,show 2*q+(i-2*q)=i by omega] at hw
    omega
  · intro h₁ h₂
    have hw := h.wall 3 (by decide) (i-3*q) (by omega) (by omega)
    rw [Nat.mul_comm q 3,show 3*q+(i-3*q)=i by omega] at hw
    omega
  · intro h₁ h₂
    have hw := h.wall 4 (by decide) (i-4*q) (by omega) (by omega)
    rw [Nat.mul_comm q 4,show 4*q+(i-4*q)=i by omega] at hw
    omega
  · intro h₁
    have hw := h.wall 5 (by decide) (i-5*q) (by omega) (by omega)
    rw [Nat.mul_comm q 5,show 5*q+(i-5*q)=i by omega] at hw
    omega

private theorem Scene.gate_ok (h : Scene q s X Y) (hi : i<5*q)
    (hx : x<64) (hp : (run s i).pos=point X Y x y) :
    gate q (5*q-i) (slot x y)=true := by
  have hx' : (run s i).pos.1=X+3-x := congrArg Prod.fst hp
  have hy' : (run s i).pos.2=Y-4+y := congrArg Prod.snd hp
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h.arrivals
  obtain ⟨w0,w1,w2,w3,w4,_⟩ := h.walls (i:=i) (by omega)
  rw [normalize hx]
  split
  · have hw := w4 (by omega) (by omega)
    have ht := travel (rotateState .east s) (show i≤5*q by omega)
    rw [rotate_run,rotate_run] at ht
    simp only [rotateState,rotatePoint] at ht
    have he : i=4*q → (run s i).pos.1=X+2 := by
      intro hem;rw [hem];exact h4
    apply down_ok <;> omega
  split
  · have hw := w3 (by omega) (by omega)
    have ht := travel s (show i≤4*q by omega)
    have he : i=3*q → (run s i).pos.2=Y-2 := by
      intro hem;rw [hem];exact h3
    apply across_ok <;> omega
  split
  · have hw := w2 (by omega) (by omega)
    have ht := travel (rotateState .east s) (show i≤3*q by omega)
    rw [rotate_run,rotate_run] at ht
    simp only [rotateState,rotatePoint] at ht
    have he : i=2*q → (run s i).pos.1=X+1 := by
      intro hem;rw [hem];exact h2
    apply down_ok <;> omega
  split
  · have hw := w1 (by omega) (by omega)
    have ht := travel s (show i≤2*q by omega)
    have he : i=q → (run s i).pos.2=Y-1 := by
      intro hem;rw [hem];exact h1
    apply across_ok <;> omega
  have hw := w0 (by omega)
  have ht := travel (rotateState .east s) (show i≤q by omega)
  rw [rotate_run,rotate_run] at ht
  simp only [rotateState,rotatePoint] at ht
  have he : i=0 → (run s i).pos.1=X := by
    intro hem;rw [hem];exact h0
  apply down_ok <;> omega

theorem Scene.inBounds (h : Scene q s X Y) (hq : 0<q) (hcap : q≤119) (i : Nat) (hi : i≤5*q) :
    InBounds q X Y (5*q-i) (run s i).pos := by
  obtain ⟨h0,_,h2,_,h4,h5⟩ := h.arrivals
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := h.walls (i:=i) hq
  have hw : (run s i).pos.1≤X+2 ∧ Y-3≤(run s i).pos.2 := by omega
  let x := (X+3-(run s i).pos.1).toNat
  let y := ((run s i).pos.2-Y+4).toNat
  have hx : x<64 := by
    unfold x
    by_cases a : i≤q
    · have := travel s (Nat.zero_le i);omega
    by_cases b : i≤2*q
    · have := travel s b;omega
    by_cases c : i≤3*q
    · have := travel s (show 2*q≤i by omega);omega
    by_cases d : i≤4*q
    · have := travel s d;omega
    have := travel s (show 4*q≤i by omega);omega
  have hp : (run s i).pos=point X Y x y := by
    apply Prod.ext <;> unfold point x y <;> dsimp only <;> omega
  refine ⟨x,y,hx,hp,?_,fun _ => h.gate_ok (by omega) hx hp⟩
  intro hn;unfold y;rw [show i=5*q by omega];omega

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Scene.inBounds
