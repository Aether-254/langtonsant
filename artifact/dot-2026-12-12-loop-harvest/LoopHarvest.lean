import LoopFresh

/-!
# Many fresh changes and arbitrarily accurate block frequency

The additive +1 in the denominator rL+1 costs only 1/r in block
length per visit for r>0. No change of any initial bit, trajectory
or time origin is made.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count Frequent)
noncomputable section

structure Harvest (s : State) (p : Point) (c L : Nat)
    (B : Nat → Nat) (K : Nat → List Point) (M : Nat → Nat)
    (E : Nat → List Point) (J : Nat → Nat) (q : Nat → Point) (b : Nat → Nat) : Prop where
  chain : Chain s p c L B K q b
  buffer : LagOne s b
  clocks : ∀ k, ∀ i ≤ k, M i ∣ b (k+1)-b k ∧
      (∀ j ≤ i, M i ∣ count s (b k) (b (k+1)-b k) (q j)) ∧
      ∀ z ∈ K i, M i ∣ count s (b k) (b (k+1)-b k) z
  gain : ∀ k j, k < j → ∀ m ≤ b k, Fresh s m (b j) (E m) (J m)

variable {s : State} {p : Point} {L c : Nat}

theorem harvest (h : Frequent (fun T _ => T=0) s p L) (r : Nat)
    (B : Nat → Nat) (K : Nat → List Point) (M : Nat → Nat) (hm : ∀ i, 0 < M i)
    (E : Nat → List Point) (J : Nat → Nat) :
    ∃ q b, Harvest s p r (r*L+1) B K M E J q b := by
  obtain ⟨F,hF,hg⟩ := separated h r s.board (fun m => m + (E m).length + J m)
  obtain ⟨q,b,hb,hc,hl,hd⟩ := hF.congruent B K M hm
  refine ⟨q,b,hc,hl,hd,?_⟩
  intro k j hj m hu
  have he := hc.later hj
  exact fresh_of_far (Nat.lt_of_le_of_lt hu he) (hg _ _ (hb k) (hb j) he m hu)

theorem Harvest.far {B M J b : Nat → Nat} {K E : Nat → List Point} {q : Nat → Point}
    (h : Harvest s p c L B K M E J q b) (k j : Nat) (hj : k < j) :
    J (b k) < Hamming.distance s (b k) (b j) :=
  (h.gain _ _ hj _ (Nat.le_refl _)).distance

theorem black_cuts (h : Frequent (fun T _ => T=0) s p L) (hs : FiniteSupport s.board) (r : Nat)
    (B : Nat → Nat) (K : Nat → List Point) (M : Nat → Nat) (hm : ∀ i, 0 < M i)
    (E : Nat → List Point) (J : Nat → Nat) :
    ∃ q b, Harvest s p r (r*L+1) B K M E J q b ∧
      ∀ k j, k < j → ∀ m ≤ b k, ∃ xs : List Point, xs.Nodup ∧ J m < xs.length ∧
        ∀ z ∈ xs, z ∉ E m ∧ (∀ u < m, (run s u).pos ≠ z) ∧
          s.board z = false ∧ (run s (b j)).board z = true ∧ count s m (b j-m) z % 2 = 1 := by
  obtain ⟨seed,hseed⟩ := hs
  obtain ⟨q,b,hh⟩ := harvest h r B K M hm (fun m => E m ++ seed) J
  refine ⟨q,b,⟨hh.chain,hh.buffer,hh.clocks,?_⟩,?_⟩
  · intro k j hj m hm
    obtain ⟨xs,hd,hl,he⟩ := hh.gain k j hj m hm
    exact ⟨xs,hd,hl,fun z hz =>
      ⟨fun h => (he z hz).1 (List.mem_append_left _ h),(he z hz).2⟩⟩
  · exact fun k j hj m hu => (hh.gain k j hj m hu).black hseed

/-- The strengthened existential criterion still concerns exactly
positive upper prefix frequency, not all recurrent centers. -/
theorem harvest_iff :
    (∃ L, Frequent (fun T _ => T=0) s p L) ↔
    ∃ D, ∀ (B : Nat → Nat) (K : Nat → List Point) (M : Nat → Nat), (∀ i, 0 < M i) →
      ∀ (E : Nat → List Point) (J : Nat → Nat), ∃ q b, Harvest s p 1 D B K M E J q b := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨1*L+1,fun B K M hm E J => harvest h 1 B K M hm E J⟩
  · rintro ⟨D,h⟩
    obtain ⟨_,_,hh⟩ := h id (fun _ => []) (fun _ => 1) (fun _ => Nat.zero_lt_one) (fun _ => []) id
    exact ⟨D+1,hh.chain.frequent⟩

end
end LangtonsAnt.RangePower.Patch.Loop
