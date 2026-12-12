import EightContacts
import FreshFees

/-!
# Exact deterministic discharge after the last merge

In this mode no passive piece remains. The one-based low nibble of the
packed position is the column plus one. Thus zero is a west exit, not
a low-height wrap. The height guard prevents unsigned underflow.
-/

namespace LangtonsAnt.FreshPieces.Eight
open EastExcursionReplay

def Allowed (p : Point) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 13 ∧ -64 ≤ p.2

def Inside (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < 13 ∧ -63 ≤ p.2

theorem nibble {p : Point} (hp : Allowed p) :
    slot p % 16 = (p.1+1).toNat := by
  unfold Allowed at hp
  unfold slot
  omega

theorem travel {p : Point} (h : Inside p) (d : Direction) :
    Allowed (move p d) ∧ jump (slot p) d = slot (move p d) ∧ (move p d).1 ≤ p.1+1 := by
  unfold Inside at h
  cases d <;> simp only [Allowed,move,jump,slot] <;> omega

theorem bump_eq {p : Point} (h : Inside p) (d : Direction) (v : Nat) :
    (if slot p%16=9 ∧ (jump (slot p) d)%16=10 then v+1 else v) =
      bump v p (move p d) := by
  obtain ⟨h₁,h₂,h₃⟩ := travel h d
  have ha : Allowed p := by unfold Inside at h; unfold Allowed; omega
  rw [h₂,nibble ha,nibble h₁,bump]
  split <;> split <;> omega

variable {s : State} {X Y parity : Int} {v t N n b f : Nat} {P : Ink}

theorem bump_count (hv : v ≤ (eastEntries (X+9) s t).length) :
    bump v (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos) ≤
      (eastEntries (X+9) s (t+1)).length := by
  have hstep : (eastEntries (X+9) s (t+1)).length =
      (eastEntries (X+9) s t).length +
      if (run s t).pos.1 < X+9 ∧ X+9 ≤ (step (run s t)).pos.1 then 1 else 0 := by
    by_cases h : (run s t).pos.1<X+9 ∧ X+9 ≤ (step (run s t)).pos.1 <;>
      simp [eastEntries,List.range_succ,h]
  rw [bump,hstep,run_succ]
  split <;> split <;> simp only [rel] at * <;> omega

theorem credit_bound (ht : t ≤ N) (hv : v ≤ (eastEntries X s t).length) :
    v ≤ (eastEntries X s N).length := by
  have hnd : (eastEntries X s t).Nodup := List.filter_sublist.nodup List.nodup_range
  refine Nat.le_trans hv (hnd.length_le_of_subset ?_)
  intro i hi
  obtain ⟨hn,hc⟩ := mem_eastEntries.mp hi
  exact mem_eastEntries.mpr ⟨by omega,hc⟩

def Back (s : State) (X : Int) (t N : Nat) : Prop :=
  ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X

theorem solid_sound
    (h : solid f b v (slot (rel X Y (run s t).pos)) (run s t).dir = true)
    (ha : Linked library X Y parity 0 (run s t) b P)
    (hp : Allowed (rel X Y (run s t).pos))
    (hv : v ≤ (eastEntries (X+9) s t).length)
    (ht : t≤N) (hcheap : (eastEntries (X+9) s N).length < 10)
    (hend : X+13 ≤ (run s N).pos.1) : Back s X t N := by
  induction f generalizing t b v with
  | zero => contradiction
  | succ f ih =>
    rw [solid] at h
    have hnib := nibble hp
    split at h
    · rename_i hz
      have := credit_bound ht hv
      refine ⟨t,Nat.le_refl _,ht,?_⟩
      simp only [Allowed,rel] at hp hz hnib
      omega
    rename_i hz
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hi : Inside (rel X Y (run s t).pos) := by
      have := h.1
      unfold Allowed at hp
      unfold Inside
      unfold slot at *
      omega
    have hf : Frame (rel X Y (run s t).pos) := by
      unfold Inside at hi; unfold Frame; omega
    have hs : t+1 ≤ N := by
      by_cases ht0 : t=N
      · rw [ht0] at hi; simp only [Inside,rel] at hi; omega
      · omega
    have hu : ¬P (run s t).pos := by
      intro hbad
      obtain ⟨k,m,_,_,_,hk,hm,_⟩ := ha.stash.take hbad
      omega
    have he : slot (rel X Y (run s t).pos)-1 = cell (rel X Y (run s t).pos) := by
      unfold Inside at hi; unfold slot cell; omega
    have hnext := h.2
    dsimp only at hnext
    rw [bump_eq hi,(travel hi _).2.1,he] at hnext
    have hh : solid f (b ^^^ 2^cell (rel X Y (run s t).pos))
        (bump v (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (slot (rel X Y (run s (t+1)).pos)) (run s (t+1)).dir = true := by
      simp only [run_succ,step,ha.read hf hu,rel_move]
      exact hnext
    have hp' : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hi _).1
    obtain ⟨j,hj,hj',hjx⟩ := ih hh (ha.step hf hu) hp' (bump_count hv) hs
    exact ⟨j,by omega,hj',hjx⟩

#print axioms solid_sound
end LangtonsAnt.FreshPieces.Eight
