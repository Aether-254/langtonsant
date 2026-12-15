import BeaconOptions

/-!
# Exact revision cost of even one binary phase question

At every stage only the colors seen to date are available.
The learner may be selected separately for each C and K. The
same readout nevertheless attains the bound simultaneously.
-/
namespace LangtonsAnt.Pigment.Beacon
open Ledger Guide
set_option maxHeartbeats 0
variable {α : Type} [DecidableEq α] {g : Nat → α} {a : List Bool → α} {C K B : Nat}

omit [DecidableEq α] in
theorem upper_rule (g : Nat → α) (C : Nat) :
    Learns g (fun xs => g (readout xs)) C := by
  rintro f ⟨_,_,_,_,_,t,s⟩
  have p : Phase f.toState (t%104) := ⟨t,⟨_,s⟩,rfl⟩
  obtain ⟨n,z⟩ := settles p
  exact ⟨_,p,n,fun k l => congrArg g (z k l)⟩

theorem upper_cost (g : Nat → α) (K : Nat) (h : C≤B) :
    Budget (fun xs => g (readout xs)) C K B := by
  rintro f ⟨_,m,_⟩ n _
  have u := Nat.le_trans (postprocess (viewPhase f) g n) (capped _ _)
  exact Nat.le_trans u (by omega)

theorem lower (d : Separating g) (w : Learns g a C) (b : Budget a C K B) : C≤B := by
  obtain ⟨f,n,h,⟨u,p⟩,_⟩ := adversary w d K
  have v := b f h n u
  omega

theorem minimax (d : Separating g) (C K B : Nat) :
    (∃ a, Learns g a C ∧ Budget a C K B) ↔ C≤B := by
  constructor
  · rintro ⟨a,w,b⟩
    exact lower d w b
  exact fun u => ⟨_,upper_rule g C,upper_cost g K u⟩

theorem toggle : Separating tag := by
  intro c e
  have q := Bool.eq_iff_iff.mp e
  have x (j : Nat) : tag (slot j)=true ↔ j%2=0 := by
    rw [tag,decide_eq_true_eq];unfold slot;omega
  rw [x,x] at q
  omega

theorem separate : Separating (fun n => n) :=
  fun c h => toggle c (congrArg tag h)

theorem binary (C K B : Nat) :
    (∃ a, Learns tag a C ∧ Budget a C K B) ↔ C≤B :=
  minimax toggle C K B

theorem whole (C K B : Nat) :
    (∃ a, Learns (fun i => i) a C ∧ Budget a C K B) ↔ C≤B :=
  minimax separate C K B

theorem optimal (C K : Nat) : Learns tag answer C ∧ Budget answer C K C ∧
    Learns (fun i => i) readout C ∧ Budget readout C K C :=
  ⟨upper_rule tag C,upper_cost tag K (Nat.le_refl _),upper_rule (fun i => i) C,
    upper_cost (fun i => i) K (Nat.le_refl _)⟩

#print axioms minimax
#print axioms binary
#print axioms whole
#print axioms optimal
end LangtonsAnt.Pigment.Beacon
