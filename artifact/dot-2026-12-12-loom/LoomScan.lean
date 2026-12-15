import LoomRow

/-!
# Lifting a block of complete returns

Observe the walk immediately after vertical moves. Only one row of
the board needs to be retained, normalized to height zero. The lower
interface is indexed by zero, the upper by one. While strictly on
one side, no event on the other interface can be skipped.
-/
namespace LangtonsAnt.Loom

structure View where
  y : Int
  down : Bool
  port : Bool
  tile : Tile

def View.line (a : View) : Int := if a.down then a.y+1 else a.y

def Away (a : View) (s : Bool) := if s then 0 < a.y else a.y < 0

def Next (a b : View) :=
  b.y = (if b.down then a.y-1 else a.y+1) ∧
  (a.y ≠ 0 → b.tile = a.tile) ∧
  (a.y = 0 → fire a.tile a.down a.port = some ⟨b.tile,!b.down,b.port⟩)

inductive Path : View → List View → Prop where
  | nil (a : View) : Path a []
  | cons {a b : View} {xs : List View} (step : Next a b) (tail : Path b xs) : Path a (b::xs)

def read (z : Int) : List View → Bits
  | [] => []
  | a::xs => if a.line=z then a.port :: read z xs else read z xs

theorem approach {a b : View} {s : Bool} (h : Next a b) (hs : Away a s) :
    b.tile=a.tile ∧ ((Away b s ∧ b.line≠0 ∧ b.line≠1) ∨
      (b.y=0 ∧ b.down=s ∧ b.line=(if s then 1 else 0))) := by
  refine ⟨h.2.1 (by unfold Away at hs;split at hs <;> omega),?_⟩
  have hh := h.1
  cases s <;> cases hd : b.down <;> simp [Away,View.line,hd] at hs hh ⊢ <;> omega

theorem leave {a b : View} (h : Next a b) (ha : a.y=0) :
    Away b (!b.down) ∧ b.line=(if !b.down then 1 else 0) := by
  have hh := h.1
  cases hd : b.down <;> simp [Away,View.line,ha,hd] at hh ⊢ <;> omega

theorem Interface {a : View} {s : Bool} (h : a.line=(if s then 1 else 0))
    (xs : List View) :
    read 0 (a::xs) = low s a.port (read 0 xs) ∧
    read 1 (a::xs) = high s a.port (read 1 xs) := by
  cases s <;> simp [read,low,high,h]

def phase (s : Bool) : Nat := if s then 1 else 0

theorem enter_word {s i : Bool} {v xs : Bits} (hv : v ≠ [])
    (he : v.length%2=phase s) (hp : v <+: low s i xs) :
    ∃ w : Bits, v=low s i w ∧ w <+: xs ∧ w.length%2=1 := by
  cases s
  · cases v with
    | nil => contradiction
    | cons a v =>
      obtain ⟨rfl,hh⟩ := List.cons_prefix_cons.mp hp
      exact ⟨v,rfl,hh,by change (v.length+1)%2=0 at he;omega⟩
  · exact ⟨v,rfl,hp,he⟩

theorem exit_word {s i : Bool} {v xs : Bits} (he : v.length%2=1)
    (hp : v <+: low s i xs) :
    ∃ w : Bits, v=low s i w ∧ w <+: xs ∧ w.length%2=phase s := by
  cases s
  · cases v with
    | nil => contradiction
    | cons a v =>
      obtain ⟨rfl,hh⟩ := List.cons_prefix_cons.mp hp
      exact ⟨v,rfl,hh,by rw [List.length_cons] at he;change _ = 0;omega⟩
  · exact ⟨v,rfl,hp,he⟩

theorem high_prefix (s i : Bool) {u v : Bits} (h : u <+: v) :
    high s i u <+: high s i v := by cases s <;> simp [high,h]

theorem scan_aux (n : Nat) {a : View} {xs : List View} {s : Bool} {u : Bits}
    (hn : xs.length≤n) (ht : Path a xs) (ha : Away a s)
    (he : u.length%2=phase s) (hp : u <+: read 0 xs) :
    ∃ v, Lift a.tile s u v ∧ v <+: read 1 xs := by
  induction n using Nat.strongRecOn generalizing a xs s u with
  | ind n ih =>
    by_cases hu : u=[]
    · subst u
      have hs : s=false := by cases s <;> simp [phase] at he ⊢
      subst s
      exact ⟨[],Lift.stop _,List.nil_prefix⟩
    cases ht with
    | nil => exact (hu (List.prefix_nil.mp hp)).elim
    | @cons a b zs h ht =>
      obtain ⟨htile,hw|hw⟩ := approach h ha
      · rw [read,ite_eq_right hw.2.1] at hp
        rw [read,ite_eq_right hw.2.2,← htile]
        exact ih zs.length (by simp at hn;omega) (Nat.le_refl _) ht hw.1 he hp
      obtain ⟨hb,rfl,hb'⟩ := hw
      obtain ⟨h₀,h₁⟩ := Interface hb' zs
      rw [h₀] at hp
      obtain ⟨w,rfl,hp',he'⟩ := enter_word hu he hp
      cases ht with
      | nil =>
        have := List.prefix_nil.mp hp'
        subst w
        contradiction
      | @cons b c ts hc ht' =>
        obtain ⟨ha',hc'⟩ := leave hc hb
        obtain ⟨h₂,h₃⟩ := Interface hc' ts
        rw [h₂] at hp'
        obtain ⟨z,rfl,hpz,hez⟩ := exit_word he' hp'
        obtain ⟨v,hl,hv⟩ := ih ts.length (by simp at hn;omega) (Nat.le_refl _) ht' ha' hez hpz
        rw [← htile,h₁,h₃]
        exact ⟨_,Lift.hit (hc.2.2 hb) hl,high_prefix _ _ (high_prefix _ _ hv)⟩

theorem scan {a : View} {xs : List View} {u : Bits} (ht : Path a xs)
    (ha : a.y<0) (he : u.length%2=0) (hp : u <+: read 0 xs) :
    ∃ v, Lift a.tile false u v ∧ v <+: read 1 xs :=
  scan_aux xs.length (Nat.le_refl _) ht ha he hp

end LangtonsAnt.Loom
