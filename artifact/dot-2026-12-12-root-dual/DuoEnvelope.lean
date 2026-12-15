import DuoWhite

/-!
# From strict prefixes to arbitrary windows

Before the first nonpositive-credit prefix, the finite profile gives
four lines simultaneously. Otherwise remove the entire prefix: it
pays for itself on the 5/24 line and on each steeper line as well.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)
open Lines (Line interpolate)

def Peak (p q : Point) (s : State) (n : Nat) :=
  ∀ k, 0<k → k≤n → 5*k<24*inside [p,q] s k

def Envelope (n V K : Nat) :=
  2*V≤n+2 ∧ 3*V≤n+8 ∧ 14*V≤3*n+74 ∧ 24*V≤5*n+K ∧ Shape n V K

def offset (a b : Nat) :=
  max (2*a-2*b) (max (6*a-10*b) (max (10*a-22*b) (16*a-50*b)))

variable {p q : Point} {s : State} {A : List Point} {m n V a b K : Nat}

theorem Peak.lift (h : Peak p q s n) : Pace p q s (5*n+1) (24*n) n := by
  intro k hk
  by_cases ht : 0<k
  · have hu := Nat.mul_le_mul_left n
      (show 5*k+1 ≤ 24*inside [p,q] s k from h k ht hk)
    rw [Nat.mul_add,Nat.mul_one,show n*(5*k)=5*n*k by ac_rfl,
        show n*(24*inside [p,q] s k)=24*n*inside [p,q] s k by ac_rfl] at hu
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · simp [show k=0 by omega]

theorem peak_bound (hc : seek m 0 0 0 Profile.white=true) (h : Peak p q s n) :
    inside [p,q] s n ≤ 30 ∧ n≤143 ∧ Envelope n (inside [p,q] s n) (toll p q) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,hs,_⟩ := pace_bounds hc (by omega) h.lift
  refine ⟨h₀,?_,h₁,h₂,h₃,h₄,hs⟩
  by_cases hn : 0<n
  · have := h n hn (Nat.le_refl _)
    omega
  · omega

theorem envelope_of (hc : seek m 0 0 0 Profile.white=true)
    (p q : Point) (s : State) (n : Nat) : Envelope n (inside [p,q] s n) (toll p q) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases he : Peak p q s n
    · exact (peak_bound hc he).2.2
    simp only [Peak,Classical.not_forall,Nat.not_lt] at he
    obtain ⟨k,hk,hl,hv⟩ := he
    have hu := ih (n-k) (by omega) (run s k)
    have hx := Adaptive.split [p,q] s k (n-k)
    rw [Nat.add_sub_of_le hl] at hx
    unfold Envelope Shape at *
    omega

theorem toll_le (p q : Point) : toll p q≤134 := by
  simp only [toll]
  split
  · exact Nat.le_refl _
  · split <;> decide

theorem offset_iff : offset a b≤K ↔
    a*2≤b*2+K ∧ a*6≤b*10+K ∧ a*10≤b*22+K ∧ a*16≤b*50+K := by
  unfold offset
  omega

theorem interpolate_all (hn : V≤n) (he : Envelope n V 134)
    (ha : 5*a≤24*b) (hk : offset a b≤K) : a*V≤b*n+K := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := offset_iff.mp hk
  unfold Envelope at he
  by_cases h : a≤b
  · exact Nat.le_trans (Nat.mul_le_mul h hn) (Nat.le_add_right _ _)
  by_cases hx : a≤2*b
  · have hw : Line 1 1 V n 2 2 := by unfold Line;omega
    have hz : Line 2 1 V n 2 2 := by unfold Line;omega
    exact (interpolate hw hz (by decide) (by decide) (by omega) (by omega)).apply h₁
  by_cases hy : a≤3*b
  · have hw : Line 2 1 V n 6 10 := by unfold Line;omega
    have hz : Line 3 1 V n 6 10 := by unfold Line;omega
    exact (interpolate hw hz (by decide) (by decide) (by omega) (by omega)).apply h₂
  by_cases hz : 3*a≤14*b
  · have hw : Line 3 1 V n 10 22 := by unfold Line;omega
    have hu : Line 14 3 V n 10 22 := by unfold Line;omega
    exact (interpolate hw hu (by decide) (by decide) (by omega) (by omega)).apply h₃
  have hw : Line 14 3 V n 16 50 := by unfold Line;omega
  have hu : Line 24 5 V n 16 50 := by unfold Line;omega
  exact (interpolate hw hu (by decide) (by decide) (by omega) (by omega)).apply h₄

theorem two_sites (hl : A.length≤2) : ∃ p q, A⊆[p,q] := by
  rcases A with _|⟨p,_|⟨q,_|⟨r,B⟩⟩⟩
  · exact ⟨O,O,by simp⟩
  · exact ⟨p,p,by simp⟩
  · exact ⟨p,q,by simp⟩
  · simp at hl

theorem affine_of (hc : seek m 0 0 0 Profile.white=true)
    (ha : 5*a≤24*b) (hk : offset a b≤K) : Adaptive.Valid 2 a b K := by
  intro s A hl n
  obtain ⟨p,q,hs⟩ := two_sites hl
  have hw : inside A s n≤inside [p,q] s n := Mouth.tally_mono (fun _ hz => hs hz) _ _
  have he := envelope_of hc p q s n
  have := toll_le p q
  have := Phase.complement A s n
  exact interpolate_all (by omega) (by unfold Envelope Shape at *;omega) ha hk

end LangtonsAnt.RangePower.Root.Duo
