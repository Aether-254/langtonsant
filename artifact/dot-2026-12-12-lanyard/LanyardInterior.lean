import LanyardTiles

/-!
# Every sufficiently late index lies inside one exact tile

The clock offset is at its settled maximum or has just
dipped by precisely 18 or 6. In either dip case the next
gap is determined and returns to the same plateau.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

def Profile (τ : Nat → Nat) (M : Int) (i : Nat) :=
  (pay τ i=M ∧ Tile τ i) ∨
  (pay τ i=M-18 ∧ τ (i+1)=τ i+46) ∨
  (pay τ i=M-6 ∧ τ (i+1)=τ i+34)

theorem location (l : cut τ n≤i) :
    ∃ j≥n, cut τ j≤i ∧ i<advance τ (cut τ j) := by
  obtain ⟨k,h,m⟩ := exists_first_nat (fun k => i<cut τ (n+k)) (by
    exact ⟨i+1,Nat.lt_of_lt_of_le (by omega) (grows τ (n+(i+1)))⟩)
  cases k with
  | zero => rw [Nat.add_zero] at h;omega
  | succ k =>
    refine ⟨n+k,by omega,Nat.le_of_not_lt (m k (by omega)),?_⟩
    exact h

theorem Tile.interior (a : Tile τ j) (l : j≤i) (h : i<advance τ j) :
    Profile τ (pay τ j) i := by
  by_cases e : i=j
  · exact .inl ⟨by rw [e],by rw [e];exact a⟩
  unfold advance at h
  split at h
  · omega
  rcases a with b|⟨b,g⟩|⟨b,g⟩
  · omega
  · split at h
    · rw [show i=j+1 by omega]
      exact .inr (.inl ⟨by unfold pay;omega,g⟩)
    omega
  split at h
  · rw [show i=j+1 by omega]
    exact .inr (.inr ⟨by unfold pay;omega,g⟩)
  omega

theorem Tight.profile (h : Tight τ) : ∃ M : Int, ∃ J, ∀ i≥J, Profile τ M i := by
  obtain ⟨K,b⟩ := h.flat
  obtain ⟨N,a⟩ := h
  refine ⟨pay τ (cut τ K),cut τ (N+K),?_⟩
  intro i l
  obtain ⟨j,g,e,w⟩ := location l
  rw [←b j (by omega)]
  exact (a j (by omega)).interior e w

#print axioms location
#print axioms Tile.interior
#print axioms Tight.profile
end LangtonsAnt.Pigment.Lanyard
