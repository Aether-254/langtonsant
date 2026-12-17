import GridWords

/-!
# Finite lists of independent choices without duplicates
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

variable {α β : Type} {xs : List α} {ys : List β}

theorem image (f : α → β) (h : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a=f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2 (fun b hb c hc => inj b (.tail a hb) c (.tail a hc))⟩
    intro he
    obtain ⟨b,hb,hf⟩ := List.mem_map.mp he
    have := inj b (.tail a hb) a (.head _) hf
    exact h.1 (this ▸ hb)

def cart (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem cart_length (xs : List α) (ys : List β) :
    (cart xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [cart]
  | cons a xs ih =>
    change ((ys.map (fun y => (a,y))) ++ cart xs ys).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem cart_mem {a : α} {b : β} :
    (a,b) ∈ cart xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [cart,List.mem_flatMap,List.mem_map]

theorem cart_nodup (hx : xs.Nodup) (hy : ys.Nodup) : (cart xs ys).Nodup := by
  induction xs with
  | nil => simp [cart]
  | cons a xs ih =>
    rw [List.nodup_cons] at hx
    change ((ys.map (fun y => (a,y))) ++ cart xs ys).Nodup
    rw [List.nodup_append]
    refine ⟨image _ hy (fun _ _ _ _ h => congrArg Prod.snd h),ih hx.2,?_⟩
    intro p hp q hq he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    subst q
    exact hx.1 (cart_mem.mp hq).1

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.image
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.cart_length
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.cart_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.cart_nodup
