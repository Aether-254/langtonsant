import RankedSlots

/-!
# One transfer as an operation on packed constraints

A proposed pair of lane words gives a matrix on *visits*, not ports.
Every old slot incident at the same visit is identified. Clock gaps
are imposed on consecutive visits within either lane. The projection
then keeps the visited-row number, the matrix row and the new clock
offset for each port in the next interface.
-/

namespace LangtonsAnt.RankPorts
open Packed

abbrev Proposal := Row (List Slot)
abbrev Frontier := Ports Slot

def join (r : Row α) := r false ++ r true
def times (v : Row Int) := (join v).map Event.time

structure Placed (ts : List Int) (r : Proposal) (v : Row Int) : Prop where
  lanesEq : ∀ b, Matches ts (r b) (v b)
  gaps : ∀ b, Gapped (v b)
  small : ∀ b, ∀ e ∈ v b, Small e.time

def fromSlot (x : Slot) : List Slot → Nat
  | [] => 0
  | y :: ys => max (x.lower y) (fromSlot x ys)

def inherited : List Slot → List Slot → Nat
  | [], _ => 0
  | x :: xs, ys => max (fromSlot x ys) (inherited xs ys)

def baseBound (cut i j : Nat) :=
  if i == j then 16384
  else if i+1 == j && j != cut then 16388 else 0

def cell (cut : Nat) (x y : Tag × Nat) :=
  max (baseBound cut x.2 y.2) (inherited x.1.time y.1.time)

def encode (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + (encode f xs <<< 17)

def raw (r : Proposal) : Table :=
  let l := (join r).zipIdx
  let cut := (r false).length
  l.map fun x => encode (cell cut x) l

private theorem encode_ok {t : Int} {xs : List α} {us : List Int} {f : α → Nat}
    (ht : Small t) (hs : ∀ u ∈ us, Small u) (hlen : xs.length = us.length)
    (hb : ∀ (i : Nat) (_hi : i < xs.length) (_hu : i < us.length),
      (f xs[i] : Int) ≤ 16384 + us[i] - t) :
    Holds t us (encode f xs) := by
  induction xs generalizing us with
  | nil =>
    have hz : us = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst us
    exact .nil
  | cons x xs ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      have ha : (f x : Int) ≤ 16384 + u - t := hb 0 (by simp) (by simp)
      have hu := hs u List.mem_cons_self
      rw [encode, Nat.shiftLeft_eq, Nat.mul_comm, show 2^17 = 131072 by decide]
      refine Holds.cons ha ?_ (ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
        (by simpa using hlen) ?_)
      · unfold Small at ht hu; omega
      · intro i hi hj
        exact hb (i+1) (by simpa using hi) (by simpa using hj)

private theorem inherit_ok {ts : List Int} {a b : Tag} {u v : Event Int}
    (ha : Identifies ts a u) (hb : Identifies ts b v)
    (hu : Small u.time) (hv : Small v.time) :
    (inherited a.time b.time : Int) ≤ 16384 + v.time - u.time := by
  have hn : (0 : Int) ≤ 16384 + v.time - u.time := by unfold Small at *; omega
  have hp : ∀ x ∈ a.time, ∀ y ∈ b.time, (x.lower y : Int) ≤ 16384 + v.time - u.time := by
    intro x hx y hy
    obtain ⟨ha, he⟩ := ha.2.2 x hx
    obtain ⟨hb, hf⟩ := hb.2.2 y hy
    exact he ▸ hf ▸ Slot.lower_ok ha hb
  suffices ∀ xs ys, (∀ x ∈ xs, ∀ y ∈ ys, (Slot.lower x y : Int) ≤ 16384 + v.time - u.time) →
      (inherited xs ys : Int) ≤ 16384 + v.time - u.time from this _ _ hp
  intro xs ys
  induction xs with
  | nil => exact fun _ => hn
  | cons x xs ih =>
    intro hh
    have hx := ih (fun a ha => hh _ (List.mem_cons_of_mem _ ha))
    have hy := hh x List.mem_cons_self
    have hy' : (fromSlot x ys : Int) ≤ 16384 + v.time - u.time := by
      clear hx hh ih
      induction ys with
      | nil => exact hn
      | cons y ys ih =>
        have hc := ih (fun z hz => hy _ (List.mem_cons_of_mem _ hz))
        have hd := hy y List.mem_cons_self
        rw [fromSlot]; omega
    rw [inherited]; omega

namespace Placed

variable {ts : List Int} {r : Proposal} {v : Row Int}

theorem size (h : Placed ts r v) : (join r).length = (join v).length := by
  simp [join, (h.lanesEq false).size, (h.lanesEq true).size]

theorem tags (h : Placed ts r v) (i : Nat) (hi : i < (join r).length) (hv : i < (join v).length) :
    Identifies ts (join r)[i] (join v)[i] := by
  have he := (h.lanesEq false).size
  unfold join at hi hv ⊢
  by_cases h₀ : i < (r false).length
  · rw [List.getElem_append_left h₀, List.getElem_append_left (by omega : i < (v false).length)]
    exact (h.lanesEq false).tags i _ _
  · rw [List.getElem_append_right (by omega : (r false).length ≤ i),
      List.getElem_append_right (by omega : (v false).length ≤ i)]
    simp only [List.length_append] at hi hv
    have ha := (h.lanesEq true).tags (i-(r false).length) (by omega) (by omega)
    simpa only [he] using ha

theorem small_all (h : Placed ts r v) : ∀ u ∈ times v, Small u := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp he with h₁|h₁
  · exact h.small false e h₁
  · exact h.small true e h₁

theorem small_at (h : Placed ts r v) (i : Nat) (hi : i < (join v).length) :
    Small (join v)[i].time := h.small_all _ (List.mem_map_of_mem (List.getElem_mem hi))

theorem adj (h : Placed ts r v) (i j : Nat)
    (hi : i < (join v).length) (hj : j < (join v).length)
    (he : i+1 = j) (hne : j ≠ (r false).length) :
    (join v)[i].time + 4 ≤ (join v)[j].time := by
  rw [(h.lanesEq false).size] at hne
  unfold join at hi hj ⊢
  by_cases h₀ : j < (v false).length
  · rw [List.getElem_append_left (by omega : i < (v false).length), List.getElem_append_left h₀]
    exact List.pairwise_iff_getElem.mp (h.gaps false) i j (by omega) h₀ (by omega)
  · rw [List.getElem_append_right (by omega : (v false).length ≤ i),
      List.getElem_append_right (by omega : (v false).length ≤ j)]
    simp only [List.length_append] at hi hj
    exact List.pairwise_iff_getElem.mp (h.gaps true) _ _ (by omega) (by omega) (by omega)

theorem raw_ok (h : Placed ts r v) : Model (times v) (raw r) := by
  have he : (join r).zipIdx.length = (times v).length := by simp [times, h.size]
  refine ⟨by simp [raw, times, h.size], ?_, h.small_all⟩
  intro i hi
  rw [pick_eq (by simpa [raw] using (show i < (join r).length by
    simpa [times, h.size] using hi) : i < (raw r).length)]
  unfold raw
  dsimp only
  rw [List.getElem_map]
  apply encode_ok (h.small_all _ (List.getElem_mem hi)) h.small_all he
  intro j hj hj'
  simp only [List.getElem_zipIdx, Nat.zero_add, times, List.getElem_map, cell]
  have hi' : i < (join r).length := by simpa [times, h.size] using hi
  have hj'' : j < (join r).length := by simpa using hj
  simp only [times, List.length_map] at hi hj'
  have ha := h.small_at i hi
  have hb := h.small_at j hj'
  have hc := inherit_ok (h.tags i hi' hi) (h.tags j hj'' hj') ha hb
  have hd : (baseBound (r false).length i j : Int) ≤
      16384 + (join v)[j].time - (join v)[i].time := by
    by_cases h₁ : i = j
    · subst j; simp [baseBound]
    · by_cases h₂ : i+1 = j ∧ j ≠ (r false).length
      · have hg := h.adj i j hi hj' h₂.1 h₂.2
        simp [baseBound, h₁, h₂]; omega
      · simp [baseBound, h₁, h₂]
        unfold Small at ha hb; omega
  omega

end Placed

end LangtonsAnt.RankPorts
