import LoomTarget
import LoomUnique

/-!
# The neighboring cuts at equality

Take the suffix starting immediately after the first crossing of
an extremal cut. The next eight cuts (four on either side) already
carry a total of at least sixty crossings on this suffix.
-/
namespace LangtonsAnt.Loom

theorem lift_seen {A B : List Bits} {a : View} {xs : List View}
    (hd : directs A B = true) (ht : Path a xs) (ha : a.y<0)
    (h₀ : Seen A (read 0 xs)) (h₁ : ¬ Bad banned (read 1 xs)) :
    Seen B (read 1 xs) := by
  obtain ⟨u,hu,hp⟩ := h₀
  obtain ⟨he,hf⟩ := lead hd hu
  obtain ⟨v,hl,hv⟩ := scan ht ha he hp
  exact (hf hl (fun h => h₁ (h.mono hv.isInfix))).mono hv

theorem tail_clean {s : State} {L : Int} {n : Nat} (hv : Vertical s)
    (hw : Strip L s (2*n)) (Z : Int) :
    ¬ Bad banned (word L Z (landings s n)) := by
  have h := clean hv hw Z
  rw [word] at h
  split at h
  · rintro ⟨u,hu,hf⟩
    exact h ⟨u,hu,List.infix_cons hf⟩
  · exact h

def shift (Z : Int) (v : Bool) (k : Int) := if v then Z-k else Z+k

def row (Z : Int) (v : Bool) (k : Int) := if v then Z-k-1 else Z+k

theorem travel {s : State} {L : Int} {n : Nat} {A B : List Bits}
    (hv : Vertical s) (hw : Strip L s (2*n)) (v : Bool) (k : Int)
    (ha : v ≠ down s ∧ k=0 ∨ 0<k)
    (hd : directs A B = true)
    (h₀ : Seen A (word L (shift (raw s) v k) (landings s n))) :
    Seen B (word L (shift (raw s) v (k+1)) (landings s n)) := by
  let Y := row (raw s) v k
  have h₀' : cut Y v 0 = shift (raw s) v k := by cases v <;> simp [Y,row,cut,shift] <;> omega
  have h₁' : cut Y v 1 = shift (raw s) v (k+1) := by cases v <;> simp [Y,row,cut,shift] <;> omega
  have hy : (project L Y v s).y<0 := by
    cases v <;> cases hs : down s <;> simp [Y,row,raw,project,level,hs] at ha ⊢ <;> omega
  have h₁ := tail_clean hv hw (shift (raw s) v (k+1))
  rw [← h₀',← read_map] at h₀
  rw [← h₁',← read_map] at h₁ ⊢
  exact lift_seen hd (walk Y v hv hw) hy h₀ h₁

theorem starts_record : Seen p0 record ∧ Seen p0 record.tail := by
  constructor
  · exact ⟨p0.head!,by decide,⟨[false],rfl⟩⟩
  · exact ⟨record.tail,by decide,List.prefix_rfl⟩

theorem first_neighbors {s : State} {L : Int} {n : Nat} (hv : Vertical s)
    (hw : Strip L s (2*n))
    (he : word L (raw s) (s::landings s n)=record) (v : Bool) :
    Seen p1 (word L (shift (raw s) v 1) (landings s n)) := by
  by_cases hd : v = down s
  · subst v
    obtain ⟨a,ha,ht⟩ := prepend_first L s (landings s n) (walk _ _ hv hw)
    obtain ⟨h₀,h₁⟩ := read_first L s (landings s n)
    have hc : cut s.pos.2 (down s) 1 = shift (raw s) (down s) 1 := by
      cases hs : down s <;> simp [cut,shift,raw,hs] <;> omega
    rw [hc] at h₁
    rw [← h₁]
    apply lift_seen links.1 ht ha
    · rw [h₀,he]
      exact starts_record.1
    · rw [h₁]
      exact tail_clean hv hw _
  · apply travel (A:=p0) hv hw v 0 (.inl ⟨hd,rfl⟩) links.1
    rw [word,ite_eq_left rfl] at he
    have ht := congrArg List.tail he
    simp only [List.tail_cons] at ht
    have hz : shift (raw s) v 0 = raw s := by cases v <;> simp [shift]
    rw [hz,ht]
    exact starts_record.2

def Prices (f : Int → Nat) (Z : Int) (v : Bool) :=
  8 ≤ f (shift Z v 1) ∧ 10 ≤ f (shift Z v 2) ∧
  6 ≤ f (shift Z v 3) ∧ 6 ≤ f (shift Z v 4)

theorem both_prices {s : State} {L : Int} {n : Nat} (hv : Vertical s)
    (hw : Strip L s (2*n))
    (he : word L (raw s) (s::landings s n)=record) (v : Bool) :
    Prices (fun Z => (word L Z (landings s n)).length) (raw s) v := by
  have h₁ := first_neighbors hv hw he v
  have h₂ := travel hv hw v 1 (.inr (by decide)) links.2.1 h₁
  have h₃ := travel hv hw v 2 (.inr (by decide)) links.2.2.1 h₂
  have h₄ := travel hv hw v 3 (.inr (by decide)) links.2.2.2 h₃
  exact ⟨h₁.bound prices.1,h₂.bound prices.2.1,
    h₃.bound prices.2.2.1,h₄.bound prices.2.2.2⟩

end LangtonsAnt.Loom
