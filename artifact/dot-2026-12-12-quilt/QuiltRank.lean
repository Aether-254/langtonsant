import QuiltTable

/-!
# Exact Boolean rectangle cover number on the encoded rows and columns

The diagonal is a fooling set: a valid rectangle cannot contain
two diagonal cells, since then both crosses would be valid.
-/
namespace LangtonsAnt.Pigment.Quilt
set_option maxHeartbeats 1000000
variable {n k : Nat} {α : Type}

def Factors (n : Nat) (pool : List α)
    (A : List Bool → α → Prop) (B : α → List Bool → Prop) :=
  ∀ xs ys : List Bool, xs.length=n → ys.length=n →
    (Fits xs ys ↔ ∃ u∈pool, A xs u ∧ B u ys)

def inputs : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (inputs n).map (false::·) ++ (inputs n).map (true::·)

theorem all_inputs {xs : List Bool} (e : xs.length=n) : xs∈inputs n := by
  subst n
  induction xs with
  | nil => exact List.mem_cons_self ..
  | cons b xs ih =>
    rw [List.length_cons,inputs,List.mem_append]
    cases b
    · exact .inl (List.mem_map_of_mem ih)
    exact .inr (List.mem_map_of_mem ih)

theorem input_count (n : Nat) : (inputs n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inputs,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ,
      Nat.mul_two]

theorem rectangles {pool : List α} {A : List Bool → α → Prop} {B : α → List Bool → Prop}
    (h : Factors n pool A B) : 2^n≤pool.length := by
  have ex : ∀ xs : List Bool, ∃ u∈pool, xs.length=n → A xs u ∧ B u xs := by
    intro xs
    by_cases e : xs.length=n
    · obtain ⟨u,a,t⟩ := (h xs xs e e).mp (refl _)
      exact ⟨u,a,fun _ => t⟩
    have l : (List.replicate n false).length=n := List.length_replicate ..
    obtain ⟨u,a,_⟩ := (h _ _ l l).mp (refl _)
    exact ⟨u,a,fun t => (e t).elim⟩
  let tag (xs : List Bool) := Classical.choose (ex xs)
  have prop (xs : List Bool) : tag xs∈pool ∧ (xs.length=n → A xs (tag xs) ∧ B (tag xs) xs) :=
    Classical.choose_spec (ex xs)
  let codes := Gloss.book (fun _ => false) n n
  have d : (codes.map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply (Gloss.nodup _ n n).imp_of_mem
    intro xs ys a b ne e
    have x := Gloss.width a
    have y := Gloss.width b
    obtain ⟨p,q⟩ := (prop xs).2 x
    obtain ⟨u,v⟩ := (prop ys).2 y
    rw [←e] at u v
    exact ne (anti ((h _ _ x y).mpr ⟨_,(prop xs).1,p,v⟩)
      ((h _ _ y x).mpr ⟨_,(prop xs).1,u,q⟩))
  have l : (codes.map tag).length=2^n := by
    unfold codes
    rw [List.length_map,Gloss.length,Gloss.full (Nat.le_refl _)]
  rw [←l]
  apply d.length_le_of_subset
  intro _ a
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp a
  exact (prop xs).1

theorem rank :
    (∃ (σ : Type) (pool : List σ) (A : List Bool → σ → Prop) (B : σ → List Bool → Prop),
      pool.length≤k ∧ Factors n pool A B) ↔ 2^n≤k := by
  constructor
  · rintro ⟨_,_,_,_,g,h⟩
    exact Nat.le_trans (rectangles h) g
  intro v
  refine ⟨List Bool,inputs n,Eq,Fits,by rwa [input_count],?_⟩
  intro xs ys x _
  constructor
  · exact fun t => ⟨xs,all_inputs x,rfl,t⟩
  rintro ⟨_,_,rfl,l⟩
  exact l

#print axioms all_inputs
#print axioms input_count
#print axioms rectangles
#print axioms rank
end LangtonsAnt.Pigment.Quilt
