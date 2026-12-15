import RippleQuarter

/-!
# Rational strip costs

For a primitive tangent (B,−A), the physical drift is d copies
of that tangent. If A and B differ in parity, both row parities
have to carry a six-per-block quarter class, and a one-block period
is impossible on a finite board.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {a : State} {U T P W s d : Nat} {v : Point} {L : Int} {F : Frame}

theorem Frame.offset (F : Frame) (d : Nat) : F.lane (F.shift d)=d := by
  unfold lane plane shift
  simp only [Int.mul_neg,Int.mul_left_comm F.C (d:Int),Int.mul_left_comm F.E (d:Int)]
  rw [←Int.sub_eq_add_neg,←Int.mul_sub,F.det,Int.mul_one]

theorem even_product {x : Int} (hx : x%2=0) (y : Int) : y*x%2=0 := by
  rw [Int.mul_emod,hx,Int.mul_zero]
  rfl

theorem Profile.lanes_even (h : Profile a U) (hr : HighwayFrom a T P v)
    (hv : v=F.shift d) : d%2=0 := by
  have hg : F.lane v=d := hv.symm ▸ F.offset d
  obtain ⟨h₁,h₂⟩ := h.even hr
  have := even_product h₁ F.C
  have := even_product h₂ F.E
  unfold Frame.lane plane at hg
  omega

theorem Frame.both_odd (F : Frame) (he : (F.A+F.B)%2=0) : F.A%2=1 ∧ F.B%2=1 := by
  have hd := F.det
  by_cases ha : F.A%2=0
  · have := even_product ha F.E
    have := even_product (show F.B%2=0 by omega) F.C
    omega
  · omega

theorem Frame.contrast (F : Frame) (a : State) (n : Nat) (L : Int) :
    (∃ b, (b=1 ∨ b=2) ∧ tint a n F L+tint a (n+b) F L=1) ∧
      ((F.A+F.B)%2=1 → tint a n F L+tint a (n+2) F L=1) := by
  by_cases ho : (F.A+F.B)%2=1
  · have he : tint a n F L+tint a (n+2) F L=1 := by
      have := second_parity F.A F.B a n
      unfold tint height
      omega
    exact ⟨⟨2,Or.inr rfl,he⟩,fun _ => he⟩
  · obtain ⟨h₁,h₂⟩ := F.both_odd (by omega)
    refine ⟨⟨1,Or.inl rfl,?_⟩,fun hh => False.elim (ho hh)⟩
    unfold tint
    rw [run_succ]
    simp only [height,plane,step]
    cases turn ((run a n).board (run a n).pos) (run a n).dir <;>
      simp only [move,Int.mul_add,Int.mul_sub,Int.mul_one] <;> omega

theorem Profile.frame_price (h : Profile a U) (hr : HighwayFrom a T P v)
    (hp : 0<P) (hs : 0<s) (hv : v=F.shift (2*s)) (hh : Inside a T P F L W) :
    6*(P/104)≤s*((W+2)/2) ∧ 5*(P/104)≤s*((W+1)/2) ∧
      ((F.A+F.B)%2=1 → 6*(P/104)≤s*((W+1)/2)) := by
  have price := h.quota hr hp hs hv hh
  obtain ⟨⟨b,hb,hc⟩,hf⟩ := F.contrast a U L
  have h₀ := price 0
  rw [quarter_shares.1,Nat.add_zero] at h₀
  have near (r : Nat) : 6*(P/104)≤s*rows W r → 6*(P/104)≤s*((W+2)/2) :=
    fun he => Nat.le_trans he (Nat.mul_le_mul_left _ (by unfold rows;omega))
  have far (r : Nat) (he : tint a U F L+r=1) :
      rows W (tint a U F L)=(W+1)/2 ∨ rows W r=(W+1)/2 := by unfold rows;omega
  refine ⟨near _ h₀,?_,?_⟩
  · have h₁ := price b
    have hg : 5≤share 4 b := by
      rcases hb with rfl|rfl
      · rw [quarter_shares.2.1];omega
      · rw [quarter_shares.2.2.1];omega
    rcases far _ hc with he|he
    · rw [he] at h₀;omega
    · rw [he] at h₁;exact Nat.le_trans (Nat.mul_le_mul_right _ hg) h₁
  · intro ho
    have h₂ := price 2
    rw [quarter_shares.2.2.1] at h₂
    rcases far _ (hf ho) with he|he
    · rwa [he] at h₀
    · rwa [he] at h₂

theorem Frame.not_diagonal (F : Frame) (ho : (F.A+F.B)%2=1) {d : Nat} (hd : 0<d) :
    ¬DiagonalDrift (F.shift d) := by
  intro h
  simp only [DiagonalDrift,shift] at h
  have hx : (d:Int)*F.B=(d:Int)*F.A ∨ (d:Int)*F.B=(d:Int)*(-F.A) := by
    rw [Int.mul_neg];omega
  have hne : (d:Int)≠0 := by omega
  rcases hx with hx|hx <;> have := Int.eq_of_mul_eq_mul_left hne hx <;> omega

theorem Profile.mixed (h : Profile a U) (hf : FiniteSupport a.board)
    (hr : HighwayFrom a T P v) (hp : 0<P) (hd : 0<d)
    (hv : v=F.shift d) (ho : (F.A+F.B)%2=1) (hh : Inside a T P F L W) :
    208≤P ∧ 12*(P/104)≤d*((W+1)/2) ∧ 48≤d*(W+1) := by
  have hh₁ : P≠104 := by
    rintro rfl
    exact F.not_diagonal ho hd (hv ▸ hr.period104_diagonal hf)
  have h₁ := h.physical hr
  have h₂ := h.lanes_even hr hv
  obtain ⟨s,h₃,rfl⟩ : ∃ s, 0<s ∧ d=2*s := ⟨d/2,by omega,by omega⟩
  have hh₂ := (h.frame_price hr hp h₃ hv hh).2.2 ho
  have hg := Nat.mul_le_mul_left s (show 2*((W+1)/2)≤W+1 by omega)
  rw [Nat.mul_left_comm] at hg
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end LangtonsAnt.Ripple.Fibre
