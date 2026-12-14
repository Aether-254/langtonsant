import LoopBuffer

/-!
# Arbitrary congruence requirements on the return blocks

A counter is any natural-valued additive observation of time intervals.
Take prefix readings modulo the requested modulus, and freeze a whole
finite list of residues as one bounded signal.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count)
noncomputable section

structure Counter where
  units : Nat → Nat → Nat
  law : Additive units

def elapsed : Counter := ⟨fun _ n => n,fun _ _ h => (Nat.add_sub_of_le h).symm⟩

def query (s : State) (p : Point) : Counter := ⟨fun T n => count s T n p,count_add s p⟩

variable {s : State} {p : Point} {c L m n r : Nat}

private def codeList (r n : Nat) : List Counter → Nat
  | [] => 0
  | f::fs => r * codeList r n fs + f.units 0 n % r

private theorem code_lt (hr : 0 < r) (n : Nat) (fs : List Counter) :
    codeList r n fs < r^fs.length := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons f fs ih =>
    rw [codeList,List.length_cons,Nat.pow_succ,Nat.mul_comm (r^_)]
    have hu := Nat.mul_le_mul_left r (show codeList r n fs+1 ≤ r^fs.length from ih)
    rw [Nat.mul_add,Nat.mul_one] at hu
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hr) _) hu

private theorem residue {f : Counter} (h : m ≤ n)
    (he : f.units 0 m % r = f.units 0 n % r) :
    r ∣ f.units m (n-m) := by
  have hu := Nat.mod_add_div (f.units 0 m) r
  have hv := Nat.mod_add_div (f.units 0 n) r
  have hl := f.law m n h
  have hi : f.units m (n-m) = r * (f.units 0 n / r) - r * (f.units 0 m / r) := by omega
  rw [hi]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

private theorem decodeList {fs : List Counter} (hr : 0 < r) (h : m ≤ n)
    (he : codeList r m fs = codeList r n fs) :
    ∀ f ∈ fs, r ∣ f.units m (n-m) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [codeList,codeList] at he
    have hx := congrArg (fun t => t % r) he
    simp only [Nat.mul_add_mod_self_left,Nat.mod_mod] at hx
    have hu := Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel (he.trans
      (congrArg (fun a => r * codeList r n fs + a) hx.symm)))
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · exact residue h hx
    · exact ih hu _ hm

theorem Screen.divisible {F : Nat → Prop} (h : Screen s p c L F) (B : Nat → Nat) (K : Nat → List Point)
    (M : Nat → Nat) (hm : ∀ i, 0 < M i) (J : (Nat → Point) → Nat → List Counter) :
    ∃ (q : Nat → Point) (b : Nat → Nat), (∀ k, F (b k)) ∧ Chain s p c L B K q b ∧ LagOne s b ∧ ∀ k, ∀ i ≤ k,
      ∀ f ∈ J q i, M i ∣ f.units (b k) (b (k+1)-b k) := by
  obtain ⟨q,b,hF,hb,hl,he⟩ := h.buffered B K
    (fun q i n => codeList (M i) n (J q i)) (fun q i => (M i)^(J q i).length)
    (fun q i n => Nat.le_of_lt (code_lt (hm i) n (J q i)))
  exact ⟨q,b,hF,hb,hl,fun k i hi => decodeList (hm i) (Nat.le_of_lt (hb.grows k)) (he k i hi)⟩

theorem Rich.divisible (h : Rich s p c L) (B : Nat → Nat) (K : Nat → List Point)
    (M : Nat → Nat) (hm : ∀ i, 0 < M i) (J : (Nat → Point) → Nat → List Counter) :
    ∃ q b, Chain s p c L B K q b ∧ LagOne s b ∧ ∀ k, ∀ i ≤ k,
      ∀ f ∈ J q i, M i ∣ f.units (b k) (b (k+1)-b k) := by
  obtain ⟨q,b,_,hx⟩ := h.screen.divisible B K M hm J
  exact ⟨q,b,hx⟩

theorem Screen.congruent {F : Nat → Prop} (h : Screen s p c L F) (B : Nat → Nat) (K : Nat → List Point)
    (M : Nat → Nat) (hm : ∀ i, 0 < M i) :
    ∃ (q : Nat → Point) (b : Nat → Nat), (∀ k, F (b k)) ∧ Chain s p c L B K q b ∧ LagOne s b ∧ ∀ k, ∀ i ≤ k,
      M i ∣ b (k+1)-b k ∧
      (∀ j ≤ i, M i ∣ count s (b k) (b (k+1)-b k) (q j)) ∧
      ∀ z ∈ K i, M i ∣ count s (b k) (b (k+1)-b k) z := by
  obtain ⟨q,b,hF,hb,hl,he⟩ := h.divisible B K M hm (fun q i =>
    elapsed :: (((List.range (i+1)).map q ++ K i).map (query s)))
  refine ⟨q,b,hF,hb,hl,?_⟩
  intro k i hi
  have hh (z : Point) (hz : z ∈ (List.range (i+1)).map q ++ K i) :
      M i ∣ count s (b k) (b (k+1)-b k) z :=
    he k i hi (query s z) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  refine ⟨he k i hi elapsed List.mem_cons_self,?_,fun z hz => hh _ (List.mem_append_right _ hz)⟩
  intro j hj
  exact hh _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))

theorem Rich.congruent (h : Rich s p c L) (B : Nat → Nat) (K : Nat → List Point)
    (M : Nat → Nat) (hm : ∀ i, 0 < M i) :
    ∃ q b, Chain s p c L B K q b ∧ LagOne s b ∧ ∀ k, ∀ i ≤ k,
      M i ∣ b (k+1)-b k ∧
      (∀ j ≤ i, M i ∣ count s (b k) (b (k+1)-b k) (q j)) ∧
      ∀ z ∈ K i, M i ∣ count s (b k) (b (k+1)-b k) z := by
  obtain ⟨q,b,_,hx⟩ := h.screen.congruent B K M hm
  exact ⟨q,b,hx⟩

end
end LangtonsAnt.RangePower.Patch.Loop
