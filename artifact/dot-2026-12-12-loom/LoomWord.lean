import LoomData
import LoomStep

/-!
# A uniform bound on the number of crossings

Any forbidden factor of a cut word that begins at its first
landing lifts to a forbidden factor at the next cut, strictly
later in time. The proof descends in the number of available
landings, not in space, so the ambient board may be infinite.
-/
namespace LangtonsAnt.Loom

theorem Strip.tail {s : State} {L : Int} {n m : Nat} (h : Strip L s n)
    (k : Nat) (hk : k+m ≤ n) : Strip L (run s k) m := by
  intro j hj
  rw [← run_add]
  exact h (k+j) (by omega)

theorem Strip.trim {s : State} {L : Int} {n m : Nat} (h : Strip L s n)
    (hm : m≤n) : Strip L s m := fun j hj => h j (by omega)

def landings (s : State) : Nat → List State
  | 0 => []
  | n+1 => run s 2 :: landings (run s 2) n

theorem walk {L : Int} {n : Nat} {s : State} (Y : Int) (v : Bool)
    (hv : Vertical s) (hw : Strip L s (2*n)) :
    Path (project L Y v s) ((landings s n).map (project L Y v)) := by
  induction n generalizing s with
  | zero => exact Path.nil _
  | succ n ih =>
    exact Path.cons (project_next Y v hv (hw 0 (by omega)) (hw 1 (by omega)))
      (ih (vert_two hv) (hw.tail 2 (by omega)))

def raw (s : State) := if down s then s.pos.2+1 else s.pos.2

def word (L Z : Int) : List State → Bits
  | [] => []
  | s::xs =>
    if raw s = Z then outer L s.pos.1 :: word L Z xs else word L Z xs

def cut (Y : Int) (v : Bool) (z : Int) := if v then Y+1-z else Y+z

theorem line_iff (L Y z : Int) (v : Bool) (s : State) :
    (project L Y v s).line=z ↔ raw s=cut Y v z := by
  cases v <;> cases hd : down s <;>
    simp [project,level,View.line,raw,cut,hd] <;> omega

theorem read_map (L Y z : Int) (v : Bool) (xs : List State) :
    read z (xs.map (project L Y v)) = word L (cut Y v z) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,read,word,ih,line_iff]
    rfl

theorem read_first (L : Int) (s : State) (xs : List State) :
    let f := project L s.pos.2 (down s)
    read 0 ((s::xs).map f) = word L (raw s) (s::xs) ∧
    read 1 ((s::xs).map f) = word L (cut s.pos.2 (down s) 1) xs := by
  dsimp only
  rw [read_map,read_map]
  have hc : cut s.pos.2 (down s) 0=raw s := by
    cases hd : down s <;> simp [cut,raw,hd]
  have hn : raw s ≠ cut s.pos.2 (down s) 1 := by
    cases hd : down s <;> simp [cut,raw,hd] <;> omega
  simp [hc,word,hn]

/-- The incoming edge of the first vertical landing is allowed in
the word. No ant update is assumed on the artificial source view. -/
theorem prepend_first (L : Int) (s : State) (xs : List State)
    (ht : Path (project L s.pos.2 (down s) s)
      (xs.map (project L s.pos.2 (down s)))) :
    ∃ a, a.y<0 ∧ Path a ((s::xs).map (project L s.pos.2 (down s))) := by
  refine ⟨⟨-1,false,false,(project L s.pos.2 (down s) s).tile⟩,by change (-1:Int)<0;decide,
    Path.cons ?_ ht⟩
  cases hd : down s <;> simp [Next,project,level,hd]

theorem no_first {L : Int} {s : State} {xs : List State}
    (ht : Path (project L s.pos.2 (down s) s)
      (xs.map (project L s.pos.2 (down s))))
    (hc : ∀ Z, ¬ Bad banned (word L Z xs)) (Z : Int) :
    ¬ Bad banned (word L Z (s::xs)) := by
  intro h
  obtain ⟨u,hu,hf⟩ := h
  rw [word] at hf
  by_cases hz : raw s=Z
  · rw [ite_eq_left hz] at hf
    rcases List.infix_cons_iff.mp hf with hp|hi
    · subst Z
      obtain ⟨a,ha,hp'⟩ := prepend_first L s xs ht
      obtain ⟨h₀,h₁⟩ := read_first L s xs
      rw [word,ite_eq_left rfl] at h₀
      rw [← h₀] at hp
      obtain ⟨v,hl,hv⟩ := scan hp' ha (shape hu).2.1 hp
      rw [h₁] at hv
      exact hc _ ((forced hu hl).mono hv.isInfix)
    · exact hc Z ⟨u,hu,hi⟩
  · rw [ite_eq_right hz] at hf
    exact hc Z ⟨u,hu,hf⟩

theorem empty_clean {L Z : Int} : ¬ Bad banned (word L Z []) := by
  rintro ⟨u,hu,hf⟩
  have h := hf.length_le
  have he := (shape hu).1
  change u.length ≤ 0 at h
  omega

theorem clean {L : Int} {n : Nat} {s : State}
    (hv : Vertical s) (hw : Strip L s (2*n)) (Z : Int) :
    ¬ Bad banned (word L Z (s::landings s n)) := by
  induction n generalizing s Z with
  | zero => exact no_first (walk _ _ hv hw) (fun _ => empty_clean) Z
  | succ n ih =>
    exact no_first (walk _ _ hv hw)
      (ih (vert_two hv) (hw.tail 2 (by omega))) Z

theorem landing_bound {L : Int} {n : Nat} {s : State}
    (hv : Vertical s) (hw : Strip L s (2*n)) (Z : Int) :
    (word L Z (s::landings s n)).length ≤ 21 :=
  Nat.le_of_lt_succ (cover_bound cover_checked (clean hv hw Z))

end LangtonsAnt.Loom
