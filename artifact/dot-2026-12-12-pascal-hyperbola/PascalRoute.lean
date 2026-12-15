import PascalEntropy

/-!
# A path carrying the root's weighted current

The path is geometric, not a claim about the order of visits.
Its last vertex is in the patch. We include the weight of one final
step to the guarded rim in the envelope of that vertex.
-/

namespace LangtonsAnt.RangePower.Pascal
open Patch (Guard)
open Root.Cone (count closed Ready push arm arm_le trim single adjacent)
noncomputable section

def spot (p : Point) (x y : Nat) : Point := (p.1+x,p.2+y)

inductive Trail (A : List Point) (p : Point) : Nat → Nat → Prop where
  | here (hp : p∈A) : Trail A p 0 0
  | east {x y} (t : Trail A p x y) (h : spot p (x+1) y ∈ A) : Trail A p (x+1) y
  | north {x y} (t : Trail A p x y) (h : spot p x (y+1) ∈ A) : Trail A p x (y+1)

variable {A : List Point} {p : Point} {x y : Nat}

theorem Trail.mem (t : Trail A p x y) : spot p x y ∈ A := by
  cases t with
  | here hp => simpa [spot] using hp
  | east _ h | north _ h => exact h

theorem push_e (p : Point) (x y : Nat) : push true (spot p x y) = spot p (x+1) y := by
  simp [push,spot,Int.add_assoc]

theorem push_n (p : Point) (x y : Nat) : push false (spot p x y) = spot p x (y+1) := by
  simp [push,spot,Int.add_assoc]

theorem last_e (x y : Nat) : weight true (x+1) y ≤ envelope (x+1) (y+1) := by
  rw [weight,core,←project,envelope]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    (Nat.pow_le_pow_right (by decide) (by simp [exp];omega))

theorem last_n (x y : Nat) : weight false x (y+1) ≤ envelope (x+1) (y+1) := by
  rw [weight,core,←advance,envelope]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    (Nat.pow_le_pow_right (by decide) (by simp [exp];omega))

variable {s : State} {n U K : Nat}

def value (s : State) (n : Nat) (p : Point) (a : Bool) (x y : Nat) :=
  weight a x y * (2*arm s n a (spot p x y)+1)

def live (s : State) (n : Nat) (p : Point) (U x y : Nat) : Prop :=
  U < value s n p true (x+1) y ∨ U < value s n p false x (y+1)

theorem continue_path (hr : Ready s n (spot p x y)) (a : Bool)
    (hh : U<value s n p a x y) : live s n p U x y := by
  by_cases he : U<value s n p true (x+1) y
  · exact Or.inl he
  right
  apply Nat.lt_of_not_ge
  intro hn
  apply Nat.not_lt_of_ge _ hh
  apply weighted _ (Nat.le_of_not_gt he) hn
  have h := hr.cross a
  cases a <;> simp only [Bool.not_false,Bool.not_true,push_e,push_n,stepX,stepY,
    Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega

theorem seed (hr : Ready s n p) (hh : U<2*(visits s n p + 1)) : live s n p U 0 0 := by
  by_cases he : U<value s n p true (0+1) 0
  · exact Or.inl he
  right
  have hv := hr.root
  have hw : weight true 1 0=4 ∧ weight false 0 1=4 := by
    simp [weight,core,paths,exp]
  have ha : spot p 1 0=push true p := by simp [spot,push]
  have hb : spot p 0 1=push false p := by simp [spot,push]
  simp only [value,hw.1,hw.2,ha,hb] at he ⊢
  omega

theorem follow (g : Guard s n A K) (m : Nat) (hm : count A (closed (spot p x y)) ≤ m)
    (t : Trail A p x y) (hr : Ready s n (spot p x y)) (hh : live s n p U x y) :
    ∃ d e, Trail A p d e ∧ U < envelope (d+1) (e+1) * (2*K+1) := by
  induction m generalizing x y with
  | zero =>
    have := single true t.mem
    omega
  | succ m ih =>
    rcases hh with he | hn
    · have ha := adjacent true (spot p x y)
      rw [push_e] at ha
      by_cases h : spot p (x+1) y ∈ A
      · have hc := single true t.mem
        have hd := hr.advance true
        rw [push_e] at hc hd
        exact ih (by omega) (t.east h) hd (continue_path hd true he)
      · have hc := Nat.le_trans (arm_le s n _ true) (g _ ⟨h,_,t.mem,ha⟩)
        exact ⟨x,y,t,Nat.lt_of_lt_of_le he (Nat.mul_le_mul (last_e x y) (by omega))⟩
    · have ha := adjacent false (spot p x y)
      rw [push_n] at ha
      by_cases h : spot p x (y+1) ∈ A
      · have hc := single false t.mem
        have hd := hr.advance false
        rw [push_n] at hc hd
        exact ih (by omega) (t.north h) hd (continue_path hd false hn)
      · have hc := Nat.le_trans (arm_le s n _ false) (g _ ⟨h,_,t.mem,ha⟩)
        exact ⟨x,y,t,Nat.lt_of_lt_of_le hn (Nat.mul_le_mul (last_n x y) (by omega))⟩

theorem route (g : Guard s n A K) (hp : p∈A) (hu : U+2<2*visits s n p) :
    ∃ d e, Trail A p d e ∧ U < envelope (d+1) (e+1) * (2*K+1) := by
  obtain ⟨t,m,hr,hg,hv⟩ := trim g (by omega : 2≤visits s n p)
  have hh := seed hr (by omega : U<2*(visits t m p+1))
  have ht : Ready t m (spot p 0 0) := by simpa [spot] using hr
  exact follow hg _ (Nat.le_refl _) (.here hp) ht hh

end
end LangtonsAnt.RangePower.Pascal
