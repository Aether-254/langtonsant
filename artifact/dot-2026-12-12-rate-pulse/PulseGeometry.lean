import PulseWalk
import PulseCorner

/-!
# All physical sketch poses pass the packed gate

In the first half of each 42-step block the next target is a new
southern row. In the second half it is a new eastern column. There are
at most ceil(distance in ticks / 2) moves on the target axis.
-/
namespace LangtonsAnt.FinitePassage.Pulse

private theorem gate_ok {n x y : Nat} (hx : x<64)
    (h :
      let k := (n+20)%42
      let a := 1+(n+20)/42
      if k≤20 then
        x≤a+k/2 ∧ a≤x ∧ a≤y ∧ (k=20 → y=a)
      else
        y≤a+1+(k-21)/2 ∧ a≤x ∧ a+1≤y ∧ (k=41 → x=a)) :
    gate n (slot x y)=true := by
  have h₀ : Nat.mod (slot x y) 64=x := by change (64*y+x)%64=x;omega
  have h₁ : Nat.div (slot x y) 64=y := by change (64*y+x)/64=y;omega
  unfold gate
  dsimp only
  simp only [h₀,h₁,Bool.cond_eq_ite,Nat.ble_eq]
  dsimp only at h
  split <;> rename_i hk
  · change (n+20)%42≤20 at hk
    rw [ite_eq_left hk] at h
    simp only [Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,Nat.beq_eq]
    exact ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,Classical.or_iff_not_imp_left.mpr
      (fun hh => h.2.2.2 (Classical.not_not.mp hh))⟩
  · change ¬(n+20)%42≤20 at hk
    rw [ite_eq_right hk] at h
    simp only [Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,Nat.beq_eq]
    exact ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,Classical.or_iff_not_imp_left.mpr
      (fun hh => h.2.2.2 (Classical.not_not.mp hh))⟩

variable {s : State} {X Y : Int}

private theorem Sketch.gate (h : Sketch s X Y) {i x y : Nat} (hi : i<105)
    (hx : x<64) (hp : (run s i).pos=point X Y x y) :
    Pulse.gate (105-i) (slot x y)=true := by
  have hr := h.right i (by omega)
  have hb := h.bottom i (by omega)
  have hx' : (run s i).pos.1=X+3-x := congrArg Prod.fst hp
  have hy' : (run s i).pos.2=Y-4+y := congrArg Prod.snd hp
  let u := i/42
  have hu : u≤2 := by unfold u;omega
  have h₀ : (105-i+20)/42=2-u := by unfold u;omega
  have h₁ : (105-i+20)%42=41-i%42 := by omega
  have hm := h.at_right u hu
  have hn := h.at_bottom u hu
  apply gate_ok hx
  dsimp only
  rw [h₀,h₁]
  split
  · have hh : u+1≤2 := by unfold u;omega
    have ht := travel s (show i≤42*(u+1) by unfold u;omega)
    have htarget := h.at_right (u+1) hh
    have hpeak : i%42=21 → (run s i).pos.2=Y-↑(u+1) := by
      intro he;rw [show i=42*u+21 by unfold u;omega];exact hn
    unfold u at *
    omega
  · have ht := travel (rotateState .east s) (show i≤42*u+21 by unfold u;omega)
    rw [rotate_run,rotate_run] at ht
    simp only [rotateState,rotatePoint] at ht
    have hpeak : i%42=0 → (run s i).pos.1=X+u := by
      intro he;rw [show i=42*u by unfold u;omega];exact hm
    unfold u at *
    omega

theorem Sketch.inBounds (h : Sketch s X Y) (i : Nat) (hi : i≤105) :
    InBounds X Y (105-i) (run s i).pos := by
  have hr := h.right i hi
  have hb := h.bottom i hi
  have ht := travel s (Nat.zero_le i)
  have h0 : (run s 0).pos.1=X := by
    simpa only [Nat.mul_zero,Int.natCast_zero,Int.add_zero] using h.at_right 0 (by decide)
  let x := (X+3-(run s i).pos.1).toNat
  let y := ((run s i).pos.2-Y+4).toNat
  have hx : x<64 := by unfold x;omega
  have hp : (run s i).pos=point X Y x y := by
    apply Prod.ext <;> unfold point x y <;> dsimp only <;> omega
  refine ⟨x,y,hx,hp,?_,fun hn => h.gate (by omega) hx hp⟩
  intro hn
  have hi' : i=105 := by omega
  have hm := h.at_bottom 2 (by decide)
  change (run s 105).pos.2=_ at hm
  unfold y;rw [hi'];omega

theorem Certified.impossible (hc : Certified) (h : Sketch s X Y) : False := by
  obtain ⟨d,hd,he,hp⟩ := h.lag
  have hf : Fits X Y s.board 0 := Fits.blank h.blank
  have heq : s.pos=point X Y 3 (4+d) := by
    rw [hp];unfold point;apply Prod.ext <;> dsimp only <;> omega
  apply scan_sound h.inBounds hf (by decide) heq
  rw [h.east]
  change launch d=true
  have : d=0 ∨ d=2 ∨ d=4 ∨ d=6 ∨ d=8 ∨ d=10 := by omega
  obtain ⟨h0,h2,h4,h6,h8,h10⟩ := hc
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h2
  · exact h4
  · exact h6
  · exact h8
  · exact h10

theorem Certified.forbidden (hc : Certified) : NoCorner :=
  noCorner_of_sketch fun _ _ _ h => hc.impossible h

end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.Sketch.inBounds
#print axioms LangtonsAnt.FinitePassage.Pulse.Certified.impossible
#print axioms LangtonsAnt.FinitePassage.Pulse.Certified.forbidden
