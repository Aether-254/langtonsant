import SignSkipCharge

/-!
# The credited edge indices are distinct and really skipped

Clipping is at the continuation cut b. A jump starting before b is
allowed; none of its earlier edges appear in the credited list.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

def slots (b : Nat) (ys : List (Nat × Nat)) :=
  ys.flatMap (fun y => chunk (max b y.1) (y.2-max b y.1))

theorem slot_length (b : Nat) (ys : List (Nat × Nat)) : (slots b ys).length=pay b ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [slots,List.flatMap_cons,List.length_append,size,pay_cons]
    exact congrArg (_+·) ih

theorem slot_iff : i∈slots b ys ↔ b≤i ∧ ∃ y∈ys, y.1≤i ∧ i<y.2 := by
  rw [slots,List.mem_flatMap]
  constructor
  · rintro ⟨y,hy,hx⟩
    rw [stamps] at hx
    exact ⟨by omega,y,hy,by omega,by omega⟩
  rintro ⟨he,y,hy,hj,hk⟩
  refine ⟨y,hy,?_⟩
  rw [stamps]
  omega

theorem Pack.indices (h : Pack s P R A b a t ys) (hi : i∈slots b ys) :
    max b a≤i ∧ i<t := by
  obtain ⟨hb,y,hy,hl,hr⟩ := slot_iff.mp hi
  obtain ⟨ha,ht,_,_⟩ := h.each y hy
  omega

theorem Pack.sorted (h : Pack s P R A b a t ys) :
    (slots b ys).Pairwise (· < ·) := by
  induction ys generalizing a with
  | nil => simp [slots]
  | cons y ys ih =>
    rw [slots,List.flatMap_cons,List.pairwise_append]
    refine ⟨(straight s _ _).sorted,ih h.tail,?_⟩
    intro i hi j hj
    rw [stamps] at hi
    have hx := h.tail.indices (i:=j) hj
    omega

theorem Pack.nodup (h : Pack s P R A b a t ys) : (slots b ys).Nodup :=
  h.sorted.imp (fun hh => Nat.ne_of_lt hh)

theorem Avoids.omitted (h : Avoids xs ys) (hi : i∈slots b ys) : i∉xs := by
  intro hx
  obtain ⟨_,y,hy,hl,hr⟩ := slot_iff.mp hi
  have := h y hy i hx
  omega

theorem Flood.certified (h : Flood s P R A K b a t xs) :
    ∃ ys, Pack s P R A b a t ys ∧ (slots b ys).Nodup ∧
      K*(t-b-(slots b ys).length)≤t-b ∧
      ∀ i∈slots b ys, b≤i ∧ i<t ∧ i∉xs ∧ ∃ y∈ys, y.1≤i ∧ i<y.2 := by
  obtain ⟨ys,hy,ha,_,hk⟩ := h
  refine ⟨ys,hy,hy.nodup,by rwa [slot_length],?_⟩
  intro i hi
  have he := slot_iff.mp hi
  exact ⟨he.1,(hy.indices hi).2,ha.omitted hi,he.2⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
