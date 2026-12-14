import LoopOutside

/-!
# Equivalences for the actual orbit

Only a finite initial segment precedes the consecutive matched returns.
Hence an occupation comparison in every block implies every strictly
weaker rational frequency comparison on sufficiently late cuts.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count Frequent)
noncomputable section

variable {s : State} {p : Point} {c L : Nat} {B b : Nat → Nat}
  {K : Nat → List Point} {q : Nat → Point}

theorem Chain.total (h : Chain s p c L B K q b) (k : Nat) :
    k ≤ visits s (b k) p ∧ c*b k ≤ L * visits s (b k) p + c*b 0 := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,Nat.le_add_left _ _⟩
  | succ k ih =>
    have he := h.active k 0 (Nat.zero_le _)
    rw [h.rooted.start] at he
    have hu := h.quota k
    have hv := splice s p (Nat.le_of_lt (h.grows k))
    rw [Nat.mul_sub] at hu
    rw [hv,Nat.mul_add]
    omega

theorem Chain.below (h : Chain s p c L B K q b) {a d : Nat} (ha : a*L < c*d) :
    ∀ k > a * (c * b 0), a * b k < d * visits s (b k) p := by
  intro k hk
  obtain ⟨hv,he⟩ := h.total k
  have hx := Nat.mul_le_mul_right (visits s (b k) p) (show a*L+1 ≤ c*d from ha)
  rw [Nat.add_mul,Nat.one_mul] at hx
  apply Nat.lt_of_mul_lt_mul_left (a:=c)
  calc
    c * (a*b k) = a * (c*b k) := by ac_rfl
    _ ≤ a * (L * visits s (b k) p + c*b 0) := Nat.mul_le_mul_left _ he
    _ = a * L * visits s (b k) p + a * (c*b 0) := by rw [Nat.mul_add,Nat.mul_assoc]
    _ < c*d*visits s (b k) p := by omega
    _ = c * (d * visits s (b k) p) := Nat.mul_assoc _ _ _

theorem Chain.frequent (h : Chain s p 1 L B K q b) :
    Frequent (fun T _ => T=0) s p (L+1) := by
  intro N
  let k := N + b 0 + 1
  have hb : k ≤ b k := by have := clocks h.grows (Nat.zero_le k);omega
  have hh := h.below (a:=1) (d:=L+1) (by omega) k (by unfold k;omega)
  rw [Nat.one_mul] at hh
  exact ⟨0,b k,by unfold k at hb ⊢;omega,rfl,hh⟩

/-- All requests are posed before selecting the cuts. The lower bounds
and moduli need not increase, and the finite test sets need not nest. -/
def Returns (s : State) (p : Point) (c L : Nat) : Prop :=
  ∀ (B : Nat → Nat) (K : Nat → List Point) (M : Nat → Nat), (∀ i, 0 < M i) →
    ∃ q b, Chain s p c L B K q b ∧ LagOne s b ∧ ∀ k, ∀ i ≤ k,
      M i ∣ b (k+1)-b k ∧
      (∀ j ≤ i, M i ∣ count s (b k) (b (k+1)-b k) (q j)) ∧
      ∀ z ∈ K i, M i ∣ count s (b k) (b (k+1)-b k) z

theorem Rich.returns (h : Rich s p c L) : Returns s p c L := h.congruent

theorem recurrent_iff :
    Recurrent (fun n => (run s n).pos) p ↔ Returns s p 0 0 := by
  refine ⟨fun h => (rich_recurrent h).returns,?_⟩
  intro h
  obtain ⟨_,_,hc,_⟩ := h id (fun _ => []) (fun _ => 1) (fun _ => Nat.zero_lt_one)
  have hh := hc.recurrent 0
  rwa [hc.rooted.start] at hh

theorem frequent_iff :
    (∃ L, Frequent (fun T _ => T=0) s p L) ↔ ∃ L, Returns s p 1 L := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,(rich_frequent h).returns⟩
  · rintro ⟨L,h⟩
    obtain ⟨_,_,hc,_⟩ := h id (fun _ => []) (fun _ => 1) (fun _ => Nat.zero_lt_one)
    exact ⟨L+1,hc.frequent⟩

end
end LangtonsAnt.RangePower.Patch.Loop
