import CloudDiagonal
import CloudFrequent
import MeshGap

/-!
# Gapless blocks for recurrent or upper-frequent sites

The common bounds for several sites survive subtraction of two prefix
vectors. For upper frequencies the original strict inequality can become
a weak one; the relative occupation tolls are unchanged.
-/

namespace LangtonsAnt.RangePower.Patch
open Occupation (count Frequent line budget Request)
noncomputable section

variable {s : State} {p : Point} {L : Nat}

theorem count_add (s : State) (p : Point) : Additive (fun T n => count s T n p) := by
  intro a b hab
  simp only [count,run_zero,Mouth.visits_eq]
  have he := Picket.Mesh.tally_add (fun q => q=p) s a (b-a)
  rwa [Nat.add_sub_of_le hab] at he

theorem recurrent_blocks (h : Recurrent (fun n => (run s n).pos) p) (B : Nat → Nat) :
    ∃ (q : Nat → Point) (b : Nat → Nat), Rooted p q ∧ b 0 = 0 ∧
      (∀ i, Recurrent (fun t => (run s t).pos) (q i)) ∧
      ∀ k, b k < b (k+1) ∧ ∀ i ≤ k,
        B k < count s (b k) (b (k+1)-b k) (q i) ∧
        count s (b k) (b (k+1)-b k) p ≤ toll i * count s (b k) (b (k+1)-b k) (q i) := by
  obtain ⟨q,N,hq,hr,hn,hs,hg⟩ := recurrent_order h id
  have hu : ∀ k, count s 0 (N k) p < count s 0 (N (k+1)) p := by
    intro k
    have hh := hg k 0 (Nat.zero_le _)
    rw [hq.start] at hh
    change visits s (N k) p < visits s (N (k+1)) p
    exact Nat.lt_of_le_of_lt (Nat.le_trans (visits_le_length _ _ _)
      (Nat.le_mul_of_pos_left _ (by omega))) hh
  obtain ⟨b,hb,hh⟩ := partition _ _ _ N (fun k => toll k * B k) (fun k => k+1)
    (count_add s p) (fun _ => count_add s p) (fun i => (count_add s (q i)).mul (toll i))
    hn hu (by intro i j hij;omega) (fun k i hi => (hs k i (by omega)).2)
  refine ⟨q,b,hq,hb,hr,?_⟩
  intro k
  obtain ⟨hl,hc,he⟩ := hh k
  refine ⟨hl,?_⟩
  intro i hi
  have ht := he i (by omega)
  exact ⟨Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le hc (Nat.le_trans ht (Nat.mul_le_mul_right _ (toll_mono hi)))),ht⟩

private def charge (s : State) (p : Point) (i : Nat) (T n : Nat) : Nat :=
  if i%2=1 then count s T n p else n

private def paid (s : State) (p : Point) (L : Nat) (q z : Nat → Point) (f : Nat → Request)
    (i : Nat) (T n : Nat) : Nat :=
  if i=0 then L * count s T n p
  else if i%2=1 then toll (i/2) * count s T n (q (i/2))
  else budget p L (f ((i-2)/2)) * count s T n (z ((i-2)/2))

private theorem duration : Additive (fun _ n => n) := by
  intro a b hab
  exact (Nat.add_sub_of_le hab).symm

private theorem charge_add (s : State) (p : Point) (i : Nat) : Additive (charge s p i) := by
  unfold charge
  by_cases hi : i%2=1
  · simp only [hi,↓reduceIte];exact count_add s p
  · simp only [hi,↓reduceIte];exact duration

private theorem paid_add (s : State) (p : Point) (L : Nat) (q z : Nat → Point) (f : Nat → Request)
    (i : Nat) : Additive (paid s p L q z f i) := by
  unfold paid
  by_cases hi : i=0
  · simp only [hi,↓reduceIte];exact (count_add s p).mul _
  by_cases hu : i%2=1 <;> simp only [hi,hu,↓reduceIte] <;> exact (count_add _ _).mul _

theorem frequent_blocks (h : Frequent (fun T _ => T=0) s p L)
    (B : Nat → Nat) (f : Nat → Request) :
    ∃ (q z : Nat → Point) (b : Nat → Nat), Rooted p q ∧ b 0 = 0 ∧
      (∀ i, line (f i).1 (z i) = (f i).2) ∧
      ∀ k, b k + B k < b (k+1) ∧
        b (k+1)-b k ≤ L * count s (b k) (b (k+1)-b k) p ∧
        ∀ i ≤ k, count s (b k) (b (k+1)-b k) p ≤ toll i * count s (b k) (b (k+1)-b k) (q i) ∧
          b (k+1)-b k ≤ budget p L (f i) * count s (b k) (b (k+1)-b k) (z i) := by
  obtain ⟨q,z,T,N,hq,hz,hn,hs⟩ := h.connected_lines f
  have he : ∀ k, ∀ i < 2*k+3, charge s p i 0 (N k) ≤ paid s p L q z f i 0 (N k) := by
    intro k i hi
    obtain ⟨ht,hp,hu⟩ := hs k
    rw [ht] at hp hu
    by_cases hi' : i=0
    · rw [hi'];simpa only [charge,paid,Nat.zero_mod,↓reduceIte,Nat.zero_ne_one] using Nat.le_of_lt hp
    by_cases hm : i%2=1
    · simp only [charge,paid,hi',hm,↓reduceIte]
      exact (hu (i/2) (by omega)).1
    · simp only [charge,paid,hi',hm,↓reduceIte]
      exact Nat.le_of_lt (hu ((i-2)/2) (by omega)).2.2
  obtain ⟨b,hb,hh⟩ := partition _ _ _ N B (fun k => 2*k+3)
    duration (charge_add s p) (paid_add s p L q z f)
    hn hn (by intro i j hij;omega) he
  refine ⟨q,z,b,hq,hb,hz,?_⟩
  intro k
  obtain ⟨hl,hc,ha⟩ := hh k
  change B k < b (k+1) - b k at hc
  refine ⟨by omega,ha 0 (by omega),?_⟩
  intro i hi
  constructor
  · have ho := ha (2*i+1) (by omega)
    simpa only [charge,paid,show (2*i+1)%2=1 by omega,show 2*i+1≠0 by omega,
      show (2*i+1)/2=i by omega,↓reduceIte] using ho
  · have ho := ha (2*i+2) (by omega)
    simpa only [charge,paid,show (2*i+2)%2≠1 by omega,show 2*i+2≠0 by omega,
      show (2*i+2-2)/2=i by omega,↓reduceIte] using ho

end
end LangtonsAnt.RangePower.Patch
