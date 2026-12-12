import FreshEntries

/-! The full fresh-cut signatures are prefix-free. Pad each signature
to its exact letter capacities. Count only the multiset permutations of
those letters, not every string shorter than the total capacity. -/
namespace LangtonsAnt.DiagonalStrip.Fresh
open EastExcursionReplay

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (by omega)

def mass (A : List Nat) (q : Nat → Nat) := (A.map q).sum
def divs (A : List Nat) (q : Nat → Nat) := (A.map (fun j => fact (q j))).prod

def permutations (A : List Nat) (q : Nat → Nat) : Nat :=
  fact (mass A q) / divs A q

def spend (q : Nat → Nat) (j : Nat) : Nat → Nat :=
  fun i => if i = j then q i - 1 else q i

def filled (A : List Nat) (B : Int) (q : Nat → Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => A.flatMap (fun j =>
      if q j = 0 then []
      else (filled A B (spend q j) n).map (fun w => mark B j :: w))

private theorem divs_pos (A : List Nat) (q : Nat → Nat) : 0 < divs A q := by
  induction A with
  | nil => exact Nat.zero_lt_one
  | cons a A ih => exact Nat.mul_pos (fact_pos _) ih

private theorem divs_of_zero {A : List Nat} {q : Nat → Nat} (hz : mass A q = 0) :
    divs A q = 1 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change q a + mass A q = 0 at hz
    change fact (q a) * divs A q = 1
    rw [show q a = 0 by omega, ih (by omega)]
    rfl

theorem spend_identities {A : List Nat} {q : Nat → Nat} {j : Nat}
    (hn : A.Nodup) (hj : j ∈ A) (hq : 0 < q j) :
    mass A (spend q j) + 1 = mass A q ∧
    divs A (spend q j) * q j = divs A q := by
  induction A with
  | nil => simp at hj
  | cons a A ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    change (spend q j a + mass A (spend q j)) + 1 = q a + mass A q ∧
      fact (spend q j a) * divs A (spend q j) * q j = fact (q a) * divs A q
    rcases List.mem_cons.mp hj with ha' | hj
    · subst a
      have hmap : A.map (spend q j) = A.map q := by
        refine List.map_congr_left fun i hi => ?_
        have hne : i ≠ j := by rintro rfl; exact ha hi
        simp only [spend, hne, ↓reduceIte]
      have hm : mass A (spend q j) = mass A q := congrArg List.sum hmap
      have hd : divs A (spend q j) = divs A q := by
        simpa only [List.map_map, Function.comp_def, divs] using
          congrArg (fun xs => (xs.map fact).prod) hmap
      have hf : fact (q j - 1) * q j = fact (q j) := by
        conv => rhs; rw [← Nat.sub_add_cancel hq, fact]
        rw [Nat.sub_add_cancel hq]
      rw [hm,hd,show spend q j j = q j - 1 by simp [spend], Nat.mul_right_comm, hf]
      omega
    · have he : a ≠ j := by rintro rfl; exact ha hj
      have ha' : spend q j a = q a := by simp [spend,he]
      obtain ⟨hm,hd⟩ := ih hn hj
      rw [ha',Nat.add_assoc,hm,Nat.mul_assoc,hd]
      simp

private theorem flatMap_scale {α β : Type} (A : List α) (g : α → List β)
    (q : α → Nat) (d c : Nat) (hp : ∀ a ∈ A, (g a).length * d = c * q a) :
    (A.flatMap g).length * d = c * (A.map q).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    rw [Nat.add_mul,hp a (by simp),ih (fun i hi => hp i (by simp [hi])),Nat.mul_add]

theorem filled_scaled (A : List Nat) (B : Int) (q : Nat → Nat) (n : Nat)
    (hn : A.Nodup) (hm : mass A q = n) :
    (filled A B q n).length * divs A q = fact n := by
  induction n generalizing q with
  | zero => rw [divs_of_zero hm]; rfl
  | succ n ih =>
    rw [filled, fact]
    conv => rhs; rw [← hm]
    apply flatMap_scale
    intro j hj
    by_cases hz : q j = 0
    · simp [hz]
    · obtain ⟨hm',hd'⟩ := spend_identities hn hj (Nat.pos_of_ne_zero hz)
      rw [ite_eq_right hz, List.length_map, ← hd', ← Nat.mul_assoc, ih _ (by omega)]

theorem filled_length (A : List Nat) (B : Int) (q : Nat → Nat) (hn : A.Nodup) :
    (filled A B q (mass A q)).length = permutations A q := by
  unfold permutations
  rw [← filled_scaled A B q (mass A q) hn rfl, Nat.mul_div_cancel _ (divs_pos A q)]

theorem pad {A : List Nat} {B : Int} {q : Nat → Nat} {w : List Int}
    (hn : A.Nodup)
    (hA : ∀ h ∈ w, ∃ j ∈ A, h = mark B j)
    (hq : ∀ j ∈ A, w.count (mark B j) ≤ q j) :
    ∃ z, w ++ z ∈ filled A B q (mass A q) := by
  induction w generalizing q with
  | nil =>
    have hs := filled_scaled A B q _ hn rfl
    have hp := fact_pos (mass A q)
    cases he : filled A B q (mass A q) with
    | nil => rw [he, List.length_nil, Nat.zero_mul] at hs; omega
    | cons z zs => exact ⟨z,by simp⟩
  | cons h w ih =>
    obtain ⟨j,hj,rfl⟩ := hA h List.mem_cons_self
    have hjp := hq j hj
    rw [List.count_cons_self] at hjp
    have hjq : q j ≠ 0 := by omega
    have hm := (spend_identities hn hj (Nat.pos_of_ne_zero hjq)).1
    obtain ⟨z,hz⟩ := ih (q := spend q j)
      (fun h hh => hA h (List.mem_cons_of_mem _ hh)) (by
        intro i hi
        have hqi := hq i hi
        by_cases e : i = j
        · subst i; simp [spend]; omega
        · rw [List.count_cons_of_ne (show mark B j ≠ mark B i by unfold mark; omega)] at hqi
          simpa only [spend,e,↓reduceIte] using hqi)
    refine ⟨z,?_⟩
    rw [← hm,filled]
    exact List.mem_flatMap.mpr ⟨j, hj, by
      rw [ite_eq_right hjq]
      exact List.mem_map.mpr ⟨w++z,hz,rfl⟩⟩

private theorem exit_not_stay {s t : State} {n : Nat} {X : Int}
    (h : Agrees X s t) (hex : Exit X t n) (hs : ∀ k, East X (run s k)) : False := by
  have he := (prefix_agrees h n (fun j _ => hs j)).1
  apply hex.outside
  unfold East
  rw [← he]
  exact hs n

/-- A complete replay from a fixed east board cannot be a proper prefix
of another. This does not require that the suffixes themselves are valid. -/
theorem padded_replay_injective {X : Int} {a b : Board} {u v z w : List Int} {s t : State}
    (hb : Boards X a b) (hu : Replay X a u s) (hv : Replay X b v t)
    (he : u ++ z = v ++ w) : u = v := by
  induction hu generalizing b v t with
  | last ent stay =>
    cases hv with
    | last ent' _ =>
      simp only [List.cons_append,List.cons.injEq] at he
      rw [he.1]
    | more ent' ex _ =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,_⟩ := he
      exact (exit_not_stay (ent.agrees hb ent') ex stay).elim
  | more ent ex _ ih =>
    cases hv with
    | last ent' stay =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,_⟩ := he
      exact (exit_not_stay (ent'.agrees hb.symm ent) ex stay).elim
    | more ent' ex' tail' =>
      obtain ⟨rfl,hrest⟩ := List.cons.inj he
      have hg := ent.agrees hb ent'
      have heq := equal_exit hg ex ex'
      cases heq
      exact congrArg _ (ih (prefix_agrees hg _ ex.inside).2.2 tail' hrest)

#print axioms filled_length
#print axioms pad
#print axioms padded_replay_injective
end LangtonsAnt.DiagonalStrip.Fresh
