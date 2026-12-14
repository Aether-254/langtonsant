import TriadStrip
import BulkCorrect
import RankedProject

/-!
# One transfer as an operation on packed constraints

A proposed triple of lane words gives a matrix on *visits*, not ports.
Every old slot incident at the same visit is identified. Clock gaps
are imposed on consecutive visits within each lane. The projection
then keeps the visited-row number, the matrix row and the new clock
offset for each port in the next interface.
-/

namespace LangtonsAnt.RankPorts.Triad
open Packed

abbrev Proposal := Row (List Slot)
abbrev Frontier := Ports Slot

def join (r : Row α) := (r .red ++ r .blue) ++ r .gold
def times (v : Row Int) := (join v).map Event.time

structure Placed (ts : List Int) (r : Proposal) (v : Row Int) : Prop where
  lanesEq : ∀ b, Matches ts (r b) (v b)
  gaps : ∀ b, Gapped (v b)
  small : ∀ b, ∀ e ∈ v b, Small e.time

def baseBound (cut stop i j : Nat) :=
  if i == j then 16384
  else if i+1 == j && j != cut && j != stop then 16388 else 0

def entry (cut stop : Nat) (x y : Tag × Nat) :=
  max (baseBound cut stop x.2 y.2) (inherited x.1.time y.1.time)

def raw (r : Proposal) : Table :=
  let l := (join r).zipIdx
  let cut := (r .red).length
  l.map fun x => encode (entry cut (cut + (r .blue).length) x) l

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

private theorem append_matching {a b : Lane} {x y : List (Event Int)}
    (ha : Matches ts a x) (hb : Matches ts b y) : Matches ts (a ++ b) (x ++ y) := by
  refine ⟨by simp [ha.size, hb.size], ?_⟩
  intro i hi hv
  have he := ha.size
  by_cases h₀ : i < a.length
  · rw [List.getElem_append_left h₀, List.getElem_append_left (by omega : i < x.length)]
    exact ha.tags i _ _
  · rw [List.getElem_append_right (by omega : a.length ≤ i),
      List.getElem_append_right (by omega : x.length ≤ i)]
    simp only [List.length_append] at hi hv
    have hh := hb.tags (i-a.length) (by omega) (by omega)
    simpa only [he] using hh

theorem joined (h : Placed ts r v) : Matches ts (join r) (join v) :=
  append_matching (append_matching (h.lanesEq .red) (h.lanesEq .blue)) (h.lanesEq .gold)

theorem size (h : Placed ts r v) : (join r).length = (join v).length := h.joined.size

theorem small_all (h : Placed ts r v) : ∀ u ∈ times v, Small u := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  simp only [join, List.mem_append] at he
  rcases he with (ha|hb)|hc
  · exact h.small .red e ha
  · exact h.small .blue e hb
  · exact h.small .gold e hc

theorem small_at (h : Placed ts r v) (i : Nat) (hi : i < (join v).length) :
    Small (join v)[i].time := h.small_all _ (List.mem_map_of_mem (List.getElem_mem hi))

theorem adj (h : Placed ts r v) (i j : Nat)
    (hi : i < (join v).length) (hj : j < (join v).length)
    (he : i+1 = j) (hne : j ≠ (r .red).length)
    (hnf : j ≠ (r .red).length + (r .blue).length) :
    (join v)[i].time + 4 ≤ (join v)[j].time := by
  rw [(h.lanesEq .red).size] at hne hnf
  rw [(h.lanesEq .blue).size, ← List.length_append] at hnf
  unfold join at hi hj ⊢
  by_cases h₀ : j < (v .red ++ v .blue).length
  · rw [List.getElem_append_left (by omega : i < (v .red ++ v .blue).length),
        List.getElem_append_left h₀]
    by_cases h₁ : j < (v .red).length
    · rw [List.getElem_append_left (by omega : i < (v .red).length), List.getElem_append_left h₁]
      exact List.pairwise_iff_getElem.mp (h.gaps .red) i j (by omega) h₁ (by omega)
    · rw [List.getElem_append_right (by omega : (v .red).length ≤ i),
        List.getElem_append_right (by omega : (v .red).length ≤ j)]
      rw [List.length_append] at h₀
      exact List.pairwise_iff_getElem.mp (h.gaps .blue) _ _ (by omega) (by omega) (by omega)
  · rw [List.getElem_append_right (by omega : (v .red ++ v .blue).length ≤ i),
      List.getElem_append_right (by omega : (v .red ++ v .blue).length ≤ j)]
    rw [List.length_append] at hi hj
    exact List.pairwise_iff_getElem.mp (h.gaps .gold) _ _ (by omega) (by omega) (by omega)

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
  simp only [List.getElem_zipIdx, Nat.zero_add, times, List.getElem_map, entry]
  have hi' : i < (join r).length := by simpa [times, h.size] using hi
  have hj'' : j < (join r).length := by simpa using hj
  simp only [times, List.length_map] at hi hj'
  have ha := h.small_at i hi
  have hb := h.small_at j hj'
  have hc := inherit_ok (h.joined.tags i hi' hi) (h.joined.tags j hj'' hj') ha hb
  have hd : (baseBound (r .red).length ((r .red).length + (r .blue).length) i j : Int) ≤
      16384 + (join v)[j].time - (join v)[i].time := by
    by_cases h₁ : i = j
    · subst j; simp [baseBound]
    · by_cases h₂ : (i+1 = j ∧ j ≠ (r .red).length) ∧ j ≠ (r .red).length + (r .blue).length
      · have hg := h.adj i j hi hj' h₂.1.1 h₂.1.2 h₂.2
        simp [baseBound, h₁, h₂]; omega
      · simp [baseBound, h₁, h₂]
        unfold Small at ha hb; omega
  omega

end Placed

end LangtonsAnt.RankPorts.Triad
