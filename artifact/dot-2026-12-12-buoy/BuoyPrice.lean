import BuoyExtend

/-!
# Arbitrary higher *minimum* price after any standard prefix

Start with a minimum presentation and choose an entry later than
both the requested prefix and the discovery of its last old mark.
The script then makes every new mark active. In particular even
an alternative initial pose cannot realize the new tape more cheaply.
-/
namespace LangtonsAnt.Pigment.Buoy
open Ledger Strata
set_option maxHeartbeats 760000
variable {x : Stream} {d c C D : Nat}

def Anchor (x : Stream) (T : Nat) := ∀ j, x (T+j)=standardColor j

theorem synchronized (h : Good (Minimal d) x) (n : Nat) :
    ∃ T≥n, ∃ k, Anchor x T ∧ ∀ xs : List Bool,
      ∃ y, Good (Minimal (d+xs.count true)) y ∧ Near y x n ∧
        Anchor y (T+duration k xs) := by
  obtain ⟨f,a,b,m,rfl,j,q⟩ := min_present h.1
  have z : EventuallyStandard f.toState := standard_trace.mp h.2
  obtain ⟨T,l,r,o,e,u⟩ := all_scripts z (n+j) 0
  refine ⟨T,by omega,lead f T 0 o,e.standard.2,?_⟩
  intro xs
  obtain ⟨ext,t,_⟩ := u _ (Nat.le_refl _) xs
  have w := ext.minimal q (by omega) a b
  rw [m] at w
  exact ⟨_,w,shorten ext.same.reads (by omega),t.standard.2⟩

theorem raise (h : Good (Minimal d) x) (n c : Nat) :
    ∃ y, Good (Minimal (d+c)) y ∧ Near y x n ∧
      ∃ T≥n, ∃ U, Anchor x T ∧ Anchor y U ∧ U%104=(T+28*c)%104 := by
  obtain ⟨T,l,k,a,u⟩ := synchronized h n
  obtain ⟨y,b,h,w⟩ := u (List.replicate c true)
  have e : (List.replicate c true).count true=c := by simp
  rw [e] at b
  refine ⟨y,b,h,T,l,_,a,w,?_⟩
  rw [duration,e]
  omega

theorem extend (h : Good (Cap C) x) (l : C≤D) (n : Nat) :
    ∃ y, Good (Minimal D) y ∧ Near y x n := by
  obtain ⟨d,q,a⟩ := cheapest h.1
  obtain ⟨y,b,v,_⟩ := raise ⟨a,h.2⟩ n (D-d)
  rw [Nat.add_sub_of_le (Nat.le_trans q l)] at b
  exact ⟨y,b,v⟩

theorem dense (C : Nat) : DenseIn (Good (Minimal C)) (Good (Cap C)) :=
  fun _ h n => extend h (Nat.le_refl _) n

theorem higher (h : Good (Cap C) x) (l : C<D) : derive (Good (Minimal D)) x := by
  intro n
  obtain ⟨y,b,v⟩ := extend h (Nat.le_of_lt l) n
  exact ⟨y,b,v,fun e => b.1.2 C l (e.symm ▸ h.1)⟩

#print axioms synchronized
#print axioms raise
#print axioms extend
#print axioms dense
#print axioms higher
end LangtonsAnt.Pigment.Buoy
