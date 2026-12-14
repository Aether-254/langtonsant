import LoopChain

/-!
# Joining adjacent return blocks and tracking arbitrary bounded signals

Any countable list of bounded functions of the cut time may be frozen
one by one. The signals can be chosen after seeing the fixed cloud.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count)
noncomputable section

variable {s : State} {p : Point} {c L i k j : Nat} {B b : Nat → Nat}
  {K : Nat → List Point} {q : Nat → Point}

theorem join {m n l : Nat} (s : State) (p : Point) (hm : m ≤ n) (hn : n ≤ l) :
    count s m (l-m) p = count s m (n-m) p + count s n (l-n) p := by
  have h₁ := splice s p hm
  have h₂ := splice s p hn
  have h₃ := splice s p (Nat.le_trans hm hn)
  omega

theorem Chain.later (h : Chain s p c L B K q b) (hk : k < j) : b k < b j := by
  have := clocks h.grows (Nat.le_of_lt hk)
  omega

theorem Chain.over (h : Chain s p c L B K q b) (hk : k < j) :
    c*(b j-b k) ≤ L * count s (b k) (b j-b k) p ∧
    ∀ i ≤ k, B k < count s (b k) (b j-b k) (q i) ∧
      count s (b k) (b j-b k) p ≤ toll i * count s (b k) (b j-b k) (q i) ∧
      ∀ z ∈ q i :: K i, (run s (b k)).board z = (run s (b j)).board z := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j=k
    · subst j
      exact ⟨h.quota _,fun i hi => ⟨h.active _ i hi,h.compare _ i hi,h.stable _ i hi⟩⟩
    have hj : k < j := by omega
    obtain ⟨hc,hs⟩ := ih hj
    have hm := Nat.le_of_lt (h.later hj)
    have hn := Nat.le_of_lt (h.grows j)
    rw [join s p hm hn]
    constructor
    · rw [show b (j+1)-b k = (b j-b k)+(b (j+1)-b j) by omega,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add hc (h.quota j)
    · intro i hi
      obtain ⟨hb,ht,hu⟩ := hs i hi
      rw [join s (q i) hm hn,Nat.mul_add]
      exact ⟨Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _),
        Nat.add_le_add ht (h.compare j i (by omega)),
        fun z hz => (hu z hz).trans (h.stable j i (by omega) z hz)⟩

theorem Chain.select (h : Chain s p c L B K q b) {a V : Nat → Nat}
    (ha : ∀ k, a k < a (k+1)) (hv : ∀ k, V k ≤ B (a k)) :
    Chain s p c L V K q (b ∘ a) := by
  have hl (k : Nat) : k ≤ a k := by have := clocks ha (Nat.zero_le k);omega
  have he (k i : Nat) (hi : i ≤ k) := (h.over (ha k)).2 i (Nat.le_trans hi (hl k))
  exact ⟨h.rooted,fun k => h.later (ha k),fun k => h.back _,
    fun k => (h.same_heading _).trans (h.same_heading _).symm,
    fun k => (h.over (ha k)).1,
    fun k i hi => Nat.lt_of_le_of_lt (hv _) (he k i hi).1,
    fun k i hi => (he k i hi).2.1,fun k i hi => (he k i hi).2.2⟩

theorem Screen.monitored {F : Nat → Prop} (h : Screen s p c L F) (B : Nat → Nat) (K : Nat → List Point)
    (u : (Nat → Point) → Nat → Nat → Nat) (U : (Nat → Point) → Nat → Nat)
    (hu : ∀ q i j, u q i j ≤ U q i) :
    ∃ (q : Nat → Point) (b : Nat → Nat), (∀ k, F (b k)) ∧ Chain s p c L B K q b ∧
      ∀ k, ∀ i ≤ k, u q i (b k) = u q i (b (k+1)) := by
  obtain ⟨q,b,hF,hh⟩ := h.chain id K
  obtain ⟨a,ha,hb,hc⟩ := monitor (fun _ _ => 0) (fun i j => u q i (b j)) (U q) B
    (fun _ _ => hu _ _ _)
  exact ⟨q,b ∘ a,fun k => hF (a k),hh.select (fun k => by have := hb k;omega) ha,fun k i hi => (hc k i hi).2⟩

theorem Rich.monitored (h : Rich s p c L) (B : Nat → Nat) (K : Nat → List Point)
    (u : (Nat → Point) → Nat → Nat → Nat) (U : (Nat → Point) → Nat → Nat)
    (hu : ∀ q i j, u q i j ≤ U q i) :
    ∃ q b, Chain s p c L B K q b ∧
      ∀ k, ∀ i ≤ k, u q i (b k) = u q i (b (k+1)) := by
  obtain ⟨q,b,_,hx⟩ := h.screen.monitored B K u U hu
  exact ⟨q,b,hx⟩

end
end LangtonsAnt.RangePower.Patch.Loop
