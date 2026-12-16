import SignCrossRecords
import BandEscape

/-!
# Escaping two squares with a reserved tail

The list of sites need not be duplicate-free. The search window has
price R L + 1 query times and does not include the extra L moves
reserved afterwards. A whole length-L tail then avoids both closed
squares, including both endpoints of that tail.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}
open RangePower.Root.Cone.Bands (horizon cover_window)

def price (R L : Nat) := horizon (2*bits (R+L))

theorem escape_two (s : State) (x y : Point) (t R L : Nat) :
    ∃ a, a≤price R L ∧
      ¬Near x (run s (t+a)).pos (R+L) ∧ ¬Near y (run s (t+a)).pos (R+L) := by
  let D := square x (R+L) ++ square y (R+L)
  have he : D.length=2*bits (R+L) := by
    rw [List.length_append,area,area,Nat.two_mul]
  apply Classical.byContradiction
  intro hn
  have hc (a : Nat) (ha : a<price R L+1) : (run s (t+a)).pos∈D := by
    rw [List.mem_append,square_mem,square_mem]
    apply Classical.byContradiction
    intro hx
    exact hn ⟨a,by omega,fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
  have hu := (cover_window s t _ D hc).1
  rw [he] at hu
  exact Nat.not_succ_le_self _ hu

theorem reserve (hh : ¬Near x (run s n).pos (R+L)) (ha : a≤L) :
    ¬Near (run s (n+a)).pos x R := by
  have he := speed s (show n≤n+a by omega) (show n+a≤n+2*L by omega)
  unfold Near at hh he ⊢
  omega

theorem outside_two (s : State) (x y : Point) (t R L : Nat) :
    ∃ n, t≤n ∧ n≤t+price R L ∧
      ∀ a, a≤L → ¬Near (run s (n+a)).pos x R ∧ ¬Near (run s (n+a)).pos y R := by
  obtain ⟨a,ha,hx,hy⟩ := escape_two s x y t R L
  exact ⟨t+a,by omega,by omega,fun _ hd => ⟨reserve hx hd,reserve hy hd⟩⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
