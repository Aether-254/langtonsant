import SignBufferPass

/-!
# One cached count-row update

On a critical column, compute the candidate string once on the
valid offsets. One admissibility test selects either that string
or its complement. Other columns use the shorter shifted counts.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}
  {F G : Film} {α : Type}

def pick (xs : Array Bool) (yes : Bool) (i : Nat) :=
  if yes then get xs i else !(get xs i)

theorem complement (u : Nat → Bool) (i : Nat) :
    trial u false i=(!(trial u true i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [trial,trial,ih]
    cases u i <;> rfl

theorem pick_ok (h : look d≤n) (hi : i≤n) :
    pick (pass u n) (test d (get (pass u n))) i=readRow d u i := by
  have hx : test d (get (pass u n))=seedBit d u :=
    test_eq (fun j hj => pass_get u (Nat.le_trans hj h))
  unfold pick readRow
  rw [hx,pass_get u hi]
  cases seedBit d u
  · exact (complement u i).symm
  rfl

def render (L : Nat) (F : Film) (m : Nat) (lo mid : Array Nat) : Array Nat :=
  let len := L+1-(m+2)
  let basic := bump (get lo) (get mid)
  if (m+2)%4=1 then
    let xs := pass (signal F m (get lo) (get mid)) (L-(m+2))
    let ok := test (m+1) (get xs)
    tab len (fun i => if pick xs ok i then get mid i else basic i)
  else tab len basic

theorem render_size (L : Nat) (F : Film) (m : Nat) (lo mid : Array Nat) :
    (render L F m lo mid).size=L+1-(m+2) := by
  unfold render
  dsimp only
  split <;> rw [size_tab]

theorem render_ok (hc : need n≤L) (hm : m+2≤n) (hi : i+(m+2)≤L)
    (lo mid : Array Nat) :
    get (render L F m lo mid) i=nextRow F m (get lo) (get mid) i := by
  have ha : i<L+1-(m+2) := by omega
  unfold render nextRow
  dsimp only
  by_cases hr : (m+2)%4=1
  · have ht := Runway.cap hm hr
    have hw : look (m+1)≤L-(m+2) := by omega
    rw [ite_eq_left hr,ite_eq_left hr,get_tab ha,
      pick_ok hw (by omega : i≤L-(m+2))]
    rfl
  rw [ite_eq_right hr,ite_eq_right hr,get_tab ha]

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer
