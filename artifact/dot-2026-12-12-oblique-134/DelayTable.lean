import BulkCorrect
import RankedProject

/-!
# Delayed frontier: one active lane and a passive list of ports

The active lane is a sorted list of visits. The passive ports skip
this layer; their relative order is not assumed. They keep all
inherited constraints when another active lane is merged.
-/
namespace LangtonsAnt.RankPorts.Delay
open Packed

structure Buffer (α : Type) where
  short : List α
  long : List α
  one : List α
  two : List α

def Buffer.incoming (u : Buffer α) (p : Bool) := if p then u.long else u.short

def Buffer.outgoing (u : Buffer α) (p : Bool) := if p then u.short else u.long

def passive (u : Buffer α) : List (Event α) :=
  u.one.map (fun x => ⟨x,true,false⟩) ++ u.two.map (fun x => ⟨x,false,false⟩)

def pair (v : List (Event α)) (u : Buffer α) : Row α :=
  fun b => if b then passive u else v

def singleton (u : Buffer Slot) : Buffer (List Slot) :=
  ⟨[],[],u.one.map (fun x => [x]), u.two.map (fun x => [x])⟩

structure Placed (ts : List Int) (r : Proposal) (v : Row Int) : Prop where
  lanesEq : ∀ b, Matches ts (r b) (v b)
  gaps : Gapped (v false)
  small : ∀ b, ∀ e ∈ v b, Small e.time

def bound (cut i j : Nat) :=
  if i == j then 16384
  else if i+1 == j && j < cut then 16388 else 0

def cell (cut : Nat) (x y : Tag × Nat) :=
  max (bound cut x.2 y.2) (inherited x.1.time y.1.time)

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
    (he : i+1 = j) (hne : j < (r false).length) :
    (join v)[i].time + 4 ≤ (join v)[j].time := by
  rw [(h.lanesEq false).size] at hne
  unfold join at hi hj ⊢
  rw [List.getElem_append_left (by omega : i < (v false).length), List.getElem_append_left hne]
  exact List.pairwise_iff_getElem.mp h.gaps i j (by omega) hne (by omega)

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
  have hd : (bound (r false).length i j : Int) ≤
      16384 + (join v)[j].time - (join v)[i].time := by
    by_cases h₁ : i = j
    · subst j; simp [bound]
    · by_cases h₂ : i+1 = j ∧ j < (r false).length
      · have hg := h.adj i j hi hj' h₂.1 h₂.2
        simp [bound, h₁, h₂]; omega
      · simp [bound, h₁, h₂]
        unfold Small at ha hb; omega
  omega

private theorem local_id (h : Placed ts r v) (b : Bool) {i : Nat} (hi : i < (v b).length) :
    beginLane r b + i < (times v).length ∧
    pick (times v) (beginLane r b + i) 0 = (v b)[i].time := by
  have he : beginLane r b + i < (times v).length := by
    cases b <;> simp [beginLane, times, join, (h.lanesEq false).size] <;> omega
  refine ⟨he, ?_⟩
  rw [pick_eq he]
  unfold times join at he ⊢
  rw [List.getElem_map]
  cases b
  · simp [beginLane, List.getElem_append_left hi]
  · simp only [beginLane, ↓reduceIte, (h.lanesEq false).size]
    rw [List.getElem_append_right (by omega : (v false).length ≤ (v false).length+i)]
    simp

theorem read_stamp (h : Placed ts r v) (m : Table) (b : Bool) {d : Int} (hd : -128 ≤ d) :
    (stamp r m b d).map (Event.retime (Slot.eval (times v))) =
      (v b).map (Event.retime (· + d)) := by
  apply List.ext_getElem
  · simp [stamp, (h.lanesEq b).size]
  intro i hi hj
  simp only [stamp, List.getElem_map, List.getElem_zipIdx, Event.retime, Slot.eval]
  have hi' : i < (r b).length := by simpa [stamp] using hi
  have hj' : i < (v b).length := by simpa using hj
  obtain ⟨he, hf, _⟩ := (h.lanesEq b).tags i hi' hj'
  rw [(h.local_id b hj').2, he, hf]
  congr 1
  omega

theorem align_stamp (h : Placed ts r v) {m : Table} (hm : Model (times v) m)
    (n a b : Bool) {d : Int} (h₀ : -128 ≤ d) (h₁ : d ≤ 128) :
    Aligns (times v) (port n a (stamp r m b d)) ((port n a (v b)).map (· + d)) := by
  constructor
  · rw [← port_retime, h.read_stamp m b h₀, port_retime]
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨e, i⟩, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨ha, hb, _⟩ := List.mem_zipIdx hi
    have hi' : i < (times v).length := by
      change i < beginLane r b + (r b).length at hb
      rw [(h.lanesEq b).size] at hb
      cases b <;> simp [beginLane, times, join, (h.lanesEq false).size] at hb ⊢ <;> omega
    refine ⟨hi', ?_, ?_, ?_⟩
    · change Holds (pick (times v) i 0) (times v) (pick m i 0)
      rw [pick_eq hi']
      exact hm.row _ hi'
    · rw [pick_eq hi']
      exact hm.small _ (List.getElem_mem hi')
    · change (128 + d).toNat ≤ 256
      omega

end Placed
end LangtonsAnt.RankPorts.Delay
