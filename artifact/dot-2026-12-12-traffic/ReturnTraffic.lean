import ReturnParticles

/-!
# Exact boundary traffic synchronization

Along an exposed row the particle update telescopes. After a local
cutoff, any two horizontal edges of the highest recurrent row have
crossing counts differing by at most their separation in *every* later
window. The cutoff depends on those edges, not the window length.
-/
namespace LangtonsAnt.Returns

instance (s : State) (x y : Int) : Decidable (Traverses s x y) := by
  unfold Traverses
  infer_instance

def pulse (s : State) (x y : Int) : Nat := if Traverses s x y then 1 else 0

def traffic (s : State) (x y : Int) (T : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => traffic s x y T n + pulse (run s (T+n)) x y

theorem traffic_mono (s : State) (x y : Int) (T : Nat) {m n : Nat} (h : m ≤ n) :
    traffic s x y T m ≤ traffic s x y T n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [traffic];omega

private theorem separate {s : State} {x y : Int} (h : Traverses s x y) :
    ¬ Traverses s (x-1) y := by
  simp only [Traverses,Prod.ext_iff] at h ⊢
  omega

private theorem no_horizontal {s : State} {x y : Int}
    (he : ¬ Traverses s x y) (hw : ¬ Traverses s (x-1) y) :
    particle (step s) (x,y) = particle s (x,y) := by
  by_cases hv : (step s).dir.horizontal = false
  · exact vertical_static hv _
  have hp : (step s).pos = move s.pos (step s).dir := rfl
  unfold Traverses at he hw
  rw [hp] at he hw
  apply particle_off
  · intro hne
    cases hd : (step s).dir <;>
      simp only [hd,move,Direction.horizontal,Prod.ext_iff] at he hw hv hne <;> first | contradiction | omega
  · rw [hp]
    intro hne
    cases hd : (step s).dir <;>
      simp only [hd,move,Direction.horizontal,Prod.ext_iff] at he hw hv hne <;> first | contradiction | omega

theorem particle_continuity {s : State} {x y : Int}
    (he : Traverses s x y → LeftSwap s x y)
    (hw : Traverses s (x-1) y → LeftSwap s (x-1) y) :
    particle (step s) (x,y) + pulse s (x-1) y = particle s (x,y) + pulse s x y := by
  unfold pulse
  by_cases h : Traverses s x y
  · rw [ite_eq_right (separate h),ite_eq_left h]
    have ⟨h₀,_,h₁,_⟩ := he h
    omega
  rw [ite_eq_right h]
  by_cases h' : Traverses s (x-1) y
  · rw [ite_eq_left h']
    have ⟨_,h₁,_,h₀⟩ := hw h'
    rw [show x-1+1=x by omega] at h₁ h₀
    omega
  rw [ite_eq_right h',no_horizontal h h']

/-- An exact continuity equation for a whole exposed time interval. -/
theorem window_balance {s : State} {x y : Int} {T n : Nat}
    (he : ∀ t, T ≤ t → t < T+n → Traverses (run s t) x y → LeftSwap (run s t) x y)
    (hw : ∀ t, T ≤ t → t < T+n → Traverses (run s t) (x-1) y →
      LeftSwap (run s t) (x-1) y) :
    particle (run s (T+n)) (x,y) + traffic s (x-1) y T n =
      particle (run s T) (x,y) + traffic s x y T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun t ht hu => he t ht (by omega)) (fun t ht hu => hw t ht (by omega))
    have h' := particle_continuity (he (T+n) (by omega) (by omega))
      (hw (T+n) (by omega) (by omega))
    rw [traffic,traffic,← Nat.add_assoc]
    change particle (step (run s (T+n))) (x,y) + _ = _
    omega

theorem Highest.local_balance {s : State} {y : Int} (h : Highest s y) (x : Int) :
    ∃ U, ∀ T ≥ U, ∀ n,
      particle (run s (T+n)) (x,y) + traffic s (x-1) y T n =
        particle (run s T) (x,y) + traffic s x y T n := by
  obtain ⟨T,hT⟩ := h.exchange x
  obtain ⟨V,hV⟩ := h.exchange (x-1)
  exact ⟨T+V,fun U hU n => window_balance
    (fun t ht _ => hT t (by omega)) (fun t ht _ => hV t (by omega))⟩

theorem Highest.sync {s : State} {y : Int} (h : Highest s y) (x : Int) (D : Nat) :
    ∃ U, ∀ T ≥ U, ∀ n,
      traffic s (x+D) y T n ≤ traffic s x y T n + D ∧
      traffic s x y T n ≤ traffic s (x+D) y T n + D := by
  induction D with
  | zero => exact ⟨0,by simp⟩
  | succ D ih =>
    obtain ⟨U,hU⟩ := ih
    obtain ⟨V,hV⟩ := h.local_balance (x+↑(D+1))
    refine ⟨U+V,fun T ht n => ?_⟩
    have hb := hV T (by omega) n
    rw [show x+↑(D+1)-1=x+D by omega] at hb
    have ha := hU T (by omega) n
    have hp := particle_bit (run s T) (x+↑(D+1),y)
    have hq := particle_bit (run s (T+n)) (x+↑(D+1),y)
    omega

theorem Highest.unbounded {s : State} {y : Int} (h : Highest s y) (x : Int) (T K : Nat) :
    ∃ n, K ≤ traffic s x y T n := by
  induction K with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨t,ht,hc⟩ := h.crosses x (T+n)
    have hm := traffic_mono s x y T (show n ≤ t-T by omega)
    refine ⟨t-T+1,?_⟩
    rw [traffic,show T+(t-T)=t by omega,pulse,ite_eq_left hc]
    omega

end LangtonsAnt.Returns
