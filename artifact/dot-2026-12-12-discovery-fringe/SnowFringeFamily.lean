import SnowFringeCut

/-!
# A palindrome at the improved frontier of the two-arm construction

Use the same shortened coil twice. The second arm is reflected
and traversed backwards. The open lower fringe is read once in
the middle; that read is white.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Fringe

def glass (A : Point) := mirror true false A A

theorem center (A : Point) : (glass A).f A=A := by
  simp [glass,mirror,image]

theorem turn_in (A : Point) (d : Bool) :
    turn false (east (!d))=(glass A).rev (east (!d)) := by
  cases d <;> rfl

theorem reflected (A z : Point) (d : Bool) :
    v d ((glass A).f z)=v d A+v d A-v d z := by
  cases d <;> simp [glass,mirror,image,v] <;> omega

variable {s t w : Trace} {d : Bool} {F : Mirror} {B D : Nat}

theorem splice (h : Open s d) : ∃ w, Seamed s s w (glass s.head.pos) := by
  have hs : ¬s.hit s.head.pos := fun hh => Int.lt_irrefl _ (h.edge _ hh)
  refine seam (center _).symm ?_ hs hs ?_
  · rw [h.face,turn_in]
  · intro z hz hh
    have hv := h.edge _ hh
    rw [reflected] at hv
    have := h.edge z hz
    omega

def Pal (w : Trace) := ∀ i, i<w.n → bit w i=bit w (w.n-1-i)

theorem palindrome (h : Seamed s s w F) : Pal w := by
  have hn := h.time
  intro i hi
  by_cases hl : i<s.n
  · have hp := (h.first i hl).2
    have hq := (h.second i hl).2
    rw [show w.n-1-i=s.n+1+(s.n-1-i) by omega]
    exact hp.trans hq.symm
  by_cases he : i=s.n
  · rw [show w.n-1-i=i by omega]
  have hj : w.n-1-i<s.n := by omega
  have hp := (h.first _ hj).2
  have hq := (h.second _ hj).2
  rw [show s.n+1+(s.n-1-(w.n-1-i))=i by omega] at hq
  exact hq.trans hp.symm

/-- Index j=0 is the one-pair coil. Its trim and splice
give three white queries and zero marks. -/
theorem peak (j : Nat) :
    ∃ w : Trace, w.n+1=4*((j+1)*(j+1)) ∧ w.cost=2*(j*(j+1)) ∧
      Pal w ∧ bit w (w.n/2)=false := by
  obtain ⟨s,d,x,y,h,hn,hc⟩ := coils (j+1)
  rw [Nat.mul_assoc 2 (j+1) (j+1)] at hn
  obtain ⟨t,ht,htn,htc,_⟩ := trim h (i:=2*((j+1)*(j+1))-2) (by
    have hg := Nat.mul_le_mul (show 1≤j+1 by omega) (show 1≤j+1 by omega)
    omega)
  obtain ⟨w,hw⟩ := splice ht
  have := hw.time
  have := hw.cost
  refine ⟨w,by omega,?_,palindrome hw,?_⟩
  · rw [Nat.succ_mul j (j+1)] at hc
    omega
  · rw [show w.n/2=t.n by omega]
    exact hw.center.2

theorem sample (j : Nat) : Witness (2*(j*(j+1))) (2*(2*(j*(j+1)))+(4*j+3)) := by
  obtain ⟨w,h,hc,_⟩ := peak j
  rw [Nat.succ_mul j (j+1)] at h
  exact of_trace ⟨w,by omega,hc⟩

theorem quadratic (h : D*D≤8*B+2*D+3) : Witness B (2*B+D) := by
  by_cases hg : D*D≤8*B+2*D
  · exact balanced hg
  let a := D/2
  have hp : D=2*a ∨ D=2*a+1 := by unfold a;omega
  rcases hp with he|he
  · rw [he,double_sq] at h hg
    omega
  rw [he,plus_sq] at h hg
  let j := a/2
  have ha : a=2*j ∨ a=2*j+1 := by unfold j;omega
  rcases ha with hj|hj
  · rw [hj,double_sq] at h hg
    omega
  rw [hj,plus_sq] at h hg
  have hb : B=2*(j*(j+1)) := by rw [Nat.mul_succ];omega
  rw [hb,show D=4*j+3 by omega]
  exact sample j

#print axioms splice
#print axioms palindrome
#print axioms peak
#print axioms sample
#print axioms quadratic
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Fringe
