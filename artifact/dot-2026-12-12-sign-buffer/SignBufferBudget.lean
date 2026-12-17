import SignBufferTape

/-!
# Box budgets in logical entries

For the chosen local observation box, count the Boolean entries
of the film exactly. Separately count entries of two source rows,
a candidate, and a target row. These are statement-level sizes,
not bounds on compiler allocation, bytes, stack use or runtime.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}
  {F G : Film} {α : Type}

def horizon (n : Nat) := max n (need n)

theorem horizon_short (hn : n≤4) : horizon n=n := by
  rw [horizon,short hn]
  omega

theorem horizon_first (h : (n-1)/4=1) : horizon n=15 := by
  unfold horizon need look blocks
  simp only [h]
  split <;> omega

theorem horizon_linear (h : (n-1)/4=k) (hk : 2≤k) : horizon n=8*k+3 := by
  unfold horizon need look blocks
  simp only [h]
  split <;> omega

theorem tape_count (F : Film) (h : (n-1)/4=k) :
    fields (pack F (horizon n) k) = if k=1 then 10 else 6*k*k := by
  have hr := count_fields (k:=k) (L:=horizon n) F (by
    intro hk
    unfold horizon
    omega)
  by_cases ht : k=1
  · rw [ht] at h hr ⊢
    rw [horizon_first h] at hr ⊢
    rw [ite_eq_left (rfl : (1:Nat)=1)]
    omega
  rw [ite_eq_right ht]
  by_cases hz : k=0
  · rw [hz] at hr ⊢
    omega
  rw [horizon_linear h (by omega)] at hr ⊢
  rw [Nat.mul_add,←Nat.mul_assoc,
    Nat.mul_comm k 8,Nat.mul_comm k 3] at hr
  simp only [Nat.mul_assoc] at hr ⊢
  omega

theorem row_entries (F : Film) (u : Nat → Bool) (h : m+2≤L) :
    (stage F L m).1.size + (stage F L m).2.size +
    (pass u (L-(m+2))).size +
    (render L F m (stage F L m).1 (stage F L m).2).size
    + 4*m + 1 = 4*L := by
  rw [(stage_size F L m).1,(stage_size F L m).2,pass_size,render_size]
  omega

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer
