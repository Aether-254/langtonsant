import AxisTenContacts
import FreshFees

/-!
# Exact deterministic discharge after the last merge

In this mode no passive piece remains. The one-based low nibble of the
packed position is the column plus one. Thus zero is a west exit, not
a low-height wrap. The height guard prevents unsigned underflow.
-/

namespace LangtonsAnt.FreshPieces.Tenth
open EastExcursionReplay

def Allowed (p : Point) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 13 ∧ -64 ≤ p.2

def Inside (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < 13 ∧ -63 ≤ p.2

theorem nibble {p : Point} (hp : Allowed p) :
    Eight.slot p % 16 = (p.1+1).toNat := by
  unfold Allowed at hp
  unfold Eight.slot
  omega

theorem travel {p : Point} (h : Inside p) (d : Direction) :
    Allowed (move p d) ∧ Eight.jump (Eight.slot p) d = Eight.slot (move p d) ∧ (move p d).1 ≤ p.1+1 := by
  unfold Inside at h
  cases d <;> simp only [Allowed,move,Eight.jump,Eight.slot] <;> omega

theorem bump₂_eq {p : Point} (h : Inside p) (d : Direction) (v : Nat) :
    (if Eight.slot p%16=2 ∧ (Eight.jump (Eight.slot p) d)%16=3 then v+1 else v) =
      bump 2 v p (move p d) := by
  obtain ⟨h₁,h₂,h₃⟩ := travel h d
  have ha : Allowed p := by unfold Inside at h; unfold Allowed; omega
  rw [h₂,nibble ha,nibble h₁,bump]
  split <;> split <;> omega

theorem bump₅_eq {p : Point} (h : Inside p) (d : Direction) (v : Nat) :
    (if Eight.slot p%16=5 ∧ (Eight.jump (Eight.slot p) d)%16=6 then v+1 else v) =
      bump 5 v p (move p d) := by
  obtain ⟨h₁,h₂,h₃⟩ := travel h d
  have ha : Allowed p := by unfold Inside at h; unfold Allowed; omega
  rw [h₂,nibble ha,nibble h₁,bump]
  split <;> split <;> omega

variable {s : State} {X Y parity : Int} {v w r₂ r₅ t N b f : Nat} {P : Ink}

abbrev count (s : State) (N : Nat) (X : Int) := (eastEntries X s N).length

private theorem increment (X : Int) (s : State) (t : Nat) :
    (eastEntries X s (t+1)).length = (eastEntries X s t).length +
    if (run s t).pos.1 < X ∧ X ≤ (run s (t+1)).pos.1 then 1 else 0 := by
  by_cases h : (run s t).pos.1<X ∧ X ≤ (step (run s t)).pos.1 <;>
    simp [eastEntries,List.range_succ,run_succ,h]

theorem bump_count {j : Int} (hv : v+w ≤ count s t (X+j)) :
    bump j v (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos)+w ≤
      count s (t+1) (X+j) := by
  unfold count at *
  rw [bump,increment]
  split <;> split <;> simp only [rel] at * <;> omega

theorem credit_bound (ht : t ≤ N) (hv : v ≤ (eastEntries X s t).length) :
    v ≤ (eastEntries X s N).length := by
  have hnd : (eastEntries X s t).Nodup := List.filter_sublist.nodup List.nodup_range
  refine Nat.le_trans hv (hnd.length_le_of_subset ?_)
  intro i hi
  obtain ⟨hn,hc⟩ := mem_eastEntries.mp hi
  exact mem_eastEntries.mpr ⟨by omega,hc⟩

theorem counts_mono (s : State) (X : Int) (ht : t≤N) : count s t X ≤ count s N X :=
  credit_bound ht (Nat.le_refl _)

theorem paid_mono {a c x y : Nat} (ha : a≤c) (hv : v≤x) (hw : w≤y) :
    a+credit₂ v+credit₅ w ≤ c+credit₂ x+credit₅ y := by
  unfold credit₂ credit₅
  omega

def Back (s : State) (X : Int) (t N : Nat) : Prop :=
  ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X

theorem solid_sound
    (h : solid f b v w (Eight.slot (rel X Y (run s t).pos)) (run s t).dir = true)
    (ha : Linked X Y parity 0 r₂ r₅ (run s t) b P)
    (hp : Allowed (rel X Y (run s t).pos))
    (hv : v+r₂ ≤ count s t (X+2)) (hw : w+r₅ ≤ count s t (X+5))
    (ht : t≤N) (hx : count s N (X+2) < 13) (hy : count s N (X+5) < 12)
    (hend : X+13 ≤ (run s N).pos.1) : Back s X t N := by
  induction f generalizing t b v w with
  | zero => contradiction
  | succ f ih =>
    rw [solid] at h
    have hnib := nibble hp
    split at h
    · rename_i hz
      have := counts_mono s (X+2) ht
      have := counts_mono s (X+5) ht
      refine ⟨t,Nat.le_refl _,ht,?_⟩
      simp only [Allowed,rel] at hp hz hnib
      omega
    rename_i hz
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hi : Inside (rel X Y (run s t).pos) := by
      have := h.1
      unfold Allowed at hp
      unfold Inside
      unfold Eight.slot at *
      omega
    have hf : Eight.Frame (rel X Y (run s t).pos) := by
      unfold Inside at hi; unfold Eight.Frame; omega
    have hs : t+1 ≤ N := by
      by_cases ht0 : t=N
      · rw [ht0] at hi; simp only [Inside,rel] at hi; omega
      · omega
    have hu : ¬P (run s t).pos := by
      intro hbad
      obtain ⟨k,m,_,_,_,_,_,hk,hm,_⟩ := ha.stash.take hbad
      omega
    have he : Eight.slot (rel X Y (run s t).pos)-1 = Eight.cell (rel X Y (run s t).pos) := by
      unfold Inside at hi; unfold Eight.slot Eight.cell; omega
    have hnext := h.2
    dsimp only at hnext
    rw [bump₂_eq hi,bump₅_eq hi,(travel hi _).2.1,he] at hnext
    have hh : solid f (b ^^^ 2^Eight.cell (rel X Y (run s t).pos))
        (bump 2 v (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 5 w (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (Eight.slot (rel X Y (run s (t+1)).pos)) (run s (t+1)).dir = true := by
      simp only [run_succ,step,ha.read hf hu,rel_move]
      exact hnext
    have hp' : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hi _).1
    obtain ⟨j,hj,hj',hjx⟩ := ih hh (ha.step hf hu) hp' (bump_count hv) (bump_count hw) hs
    exact ⟨j,by omega,hj',hjx⟩

#print axioms solid_sound
end LangtonsAnt.FreshPieces.Tenth
