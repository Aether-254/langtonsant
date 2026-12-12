import SevenMachine
import FreshFees

/-!
# Paying the ninth crossing eight columns away

The thirteen exceptional first arrivals at X+8 carry a completely known
east board: all passive pieces were consumed. Keep the old eight columns
as the low bank and another eight columns as the high bank. On each
replay we require a west return or eight further east entries into X+8
before the ant can reach X+11.
-/

namespace LangtonsAnt.FreshPieces.Seven

open EastExcursionReplay

def read (a b : Nat) (p : Point) : Bool :=
  if p.1 < 8 then a.testBit (cell p)
  else b.testBit (cell (p.1-8,p.2))

def update (a b : Nat) (p : Point) : Nat × Nat :=
  if p.1 < 8 then (a ^^^ 2^(cell p),b)
  else (a,b ^^^ 2^(cell (p.1-8,p.2)))

def charge (n : Nat) (p q : Point) : Nat :=
  if p.1 < 8 ∧ 8 ≤ q.1 then n-1 else n

def high : Nat → Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, _, _, _, _ => false
  | f+1,n,a,b,p,d =>
    if n=0 ∨ p.1 < 0 then true else
    decide (p.1 < 11 ∧ -32 ≤ p.2) &&
      let e := turn (read a b p) d
      let q := move p e
      let banks := update a b p
      high f (charge n p q) banks.1 banks.2 q e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem high_ok :
    (tickets.all fun t => high 181 8 t.1 0 (8,t.2) .east) = true := by decide +kernel

def Wide (s : State) (X Y : Int) (a b : Nat) : Prop :=
  ∀ r : Point, X ≤ r.1 → (s.board r=true ↔ live X Y a r ∨ live (X+8) Y b r)

variable {s : State} {X Y : Int} {a b n N t f : Nat}

private theorem rel8 (X Y : Int) (p : Point) :
    rel (X+8) Y p = ((rel X Y p).1-8,(rel X Y p).2) := by
  apply Prod.ext <;> simp only [rel] <;> omega

theorem Wide.read_here (h : Wide s X Y a b)
    (hx : X ≤ s.pos.1) (hu : s.pos.1 < X+11) (hy : -32 ≤ s.pos.2-Y) :
    s.board s.pos = read a b (rel X Y s.pos) := by
  have ha := h s.pos hx
  apply Bool.eq_iff_iff.mpr
  rw [ha,read]
  split
  · rename_i hl
    have hf : Frame (rel X Y s.pos) := by simp only [rel,Frame] at *; omega
    have hnf : ¬ Frame (rel (X+8) Y s.pos) := by simp only [rel,Frame] at *; omega
    simp [live,hf,hnf]
  · rename_i hl
    have hf : Frame (rel (X+8) Y s.pos) := by simp only [rel,Frame] at *; omega
    have hnf : ¬ Frame (rel X Y s.pos) := by simp only [rel,Frame] at *; omega
    simp only [live,hf,hnf,false_and,true_and,false_or]
    rw [rel8]

theorem Wide.next (h : Wide s X Y a b)
    (hx : X ≤ s.pos.1) (hu : s.pos.1 < X+11) (hy : -32 ≤ s.pos.2-Y) :
    let c := update a b (rel X Y s.pos)
    Wide (step s) X Y c.1 c.2 := by
  intro c r hr
  have ha := h r hr
  change flip s.board s.pos r = true ↔ _
  dsimp only [c,update]
  split
  · rename_i hl
    have hf : Frame (rel X Y s.pos) := by simp only [rel,Frame] at *; omega
    have hnf : ¬ live (X+8) Y b s.pos := by
      intro hp
      have := hp.1
      simp only [rel,Frame] at *
      omega
    simp only [live_xor hf]
    by_cases he : r=s.pos
    · subst r; simp [hnf] at ha; simp [hnf,←ha]
    · rw [flip_other _ he,ite_eq_right he]
      exact ha
  · rename_i hl
    have hf : Frame (rel (X+8) Y s.pos) := by simp only [rel,Frame] at *; omega
    have hnf : ¬ live X Y a s.pos := by
      intro hp
      have := hp.1
      simp only [rel,Frame] at *
      omega
    simp only [←rel8,live_xor hf]
    by_cases he : r=s.pos
    · subst r; simp [hnf] at ha; simp [hnf,←ha]
    · rw [flip_other _ he,ite_eq_right he]
      exact ha

def Paid (s : State) (X : Int) (N : Nat) : Prop :=
  9 ≤ (eastEntries (X+8) s N).length

def Retreat (s : State) (X : Int) (t N : Nat) : Prop :=
  ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X

theorem Retreat.weaken {t' : Nat} (h : Retreat s X t N) (ht : t' ≤ t) : Retreat s X t' N := by
  obtain ⟨u,hu,h₁,h₂⟩ := h
  exact ⟨u,by omega,h₁,h₂⟩

private theorem credit {t : Nat} (hn : 9 ≤ (eastEntries (X+8) s t).length+n) :
    9 ≤ (eastEntries (X+8) s (t+1)).length +
      charge n (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos) := by
  by_cases hx : (run s t).pos.1 < X+8 ∧ X+8 ≤ (run s (t+1)).pos.1
  · have hx' : (rel X Y (run s t).pos).1<8 ∧ 8 ≤ (rel X Y (run s (t+1)).pos).1 := by
      simp only [rel]; omega
    have he : (eastEntries (X+8) s (t+1)).length =
        (eastEntries (X+8) s t).length+1 := by
      simp only [eastEntries,List.range_succ,List.filter_append,List.length_append]
      rw [run_succ] at hx
      simp [hx]
    rw [he,charge,ite_eq_left hx']
    omega
  · have hx' : ¬ ((rel X Y (run s t).pos).1<8 ∧ 8 ≤ (rel X Y (run s (t+1)).pos).1) := by
      simp only [rel]; omega
    have he : (eastEntries (X+8) s (t+1)).length =
        (eastEntries (X+8) s t).length := by
      simp only [eastEntries,List.range_succ,List.filter_append,List.length_append]
      rw [run_succ] at hx
      simp [hx]
    rw [he,charge,ite_eq_right hx']
    exact hn

theorem high_sound
    (h : high f n a b (rel X Y (run s t).pos) (run s t).dir=true)
    (hw : Wide (run s t) X Y a b)
    (hn : 9 ≤ (eastEntries (X+8) s t).length+n)
    (ht : t≤N) (he : X+11 ≤ (run s N).pos.1) :
    Paid s X N ∨ Retreat s X t N := by
  induction f generalizing t a b n with
  | zero => contradiction
  | succ f ih =>
    rw [high] at h
    split at h
    · rename_i hz
      rcases hz with h0|hw
      · have hsub : eastEntries (X+8) s t ⊆ eastEntries (X+8) s N := by
          intro i hi
          obtain ⟨h₁,h₂⟩ := mem_eastEntries.mp hi
          exact mem_eastEntries.mpr ⟨by omega,h₂⟩
        have hnd : (eastEntries (X+8) s t).Nodup := List.filter_sublist.nodup List.nodup_range
        have hle := hnd.length_le_of_subset hsub
        left
        unfold Paid
        omega
      · right
        simp only [rel] at hw
        exact ⟨t,Nat.le_refl _,ht,by omega⟩
    rename_i hz
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hu,hy⟩ := h.1
    simp only [rel] at hu hy hz
    have hx : X ≤ (run s t).pos.1 := by omega
    have hu' : (run s t).pos.1 < X+11 := by omega
    have ht' : t+1≤N := by
      by_cases ht0 : t=N
      · rw [ht0] at hu; omega
      · omega
    have hw' := hw.next hx hu' hy
    have hc := credit (Y:=Y) hn
    let u := update a b (rel X Y (run s t).pos)
    have h' : high f (charge n (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        u.1 u.2 (rel X Y (run s (t+1)).pos) (run s (t+1)).dir=true := by
      simp only [run_succ,step,hw.read_here hx hu' hy,rel_move]
      exact h.2
    rcases ih h' hw' hc ht' with h|h
    · exact .inl h
    · exact .inr (h.weaken (by omega))

private theorem crossed (hx : s.pos.1 < X) (he : X ≤ (run s t).pos.1) :
    1 ≤ (eastEntries X s t).length := by
  obtain ⟨j,hj,hp,hm⟩ := least_witness (fun j => East X (run s j)) t he
  have hj' : j ≠ 0 := by
    intro h0
    rw [h0,run_zero] at hp
    unfold East at hp
    omega
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  exact List.length_pos_of_mem (mem_eastEntries.mpr
    (show i<t ∧ Crossing X s i from ⟨by omega,hm _ (by omega),hp⟩))

def Lone (s : State) (X Y : Int) (b : Nat) : Prop :=
  ∀ r : Point, X ≤ r.1 → (s.board r = true ↔ live X Y b r)

theorem solid_sound (h : solid f b (rel X Y (run s t).pos) (run s t).dir=true)
    (hw : Lone (run s t) X Y b) (hx : s.pos.1 < X)
    (ht : t≤N) (he : X+11 ≤ (run s N).pos.1) :
    Paid s X N ∨ Retreat s X t N := by
  induction f generalizing t b with
  | zero => contradiction
  | succ f ih =>
    rw [solid] at h
    split at h
    · rename_i hwest
      simp only [rel] at hwest
      exact .inr ⟨t,Nat.le_refl _,ht,by omega⟩
    rename_i hwest
    split at h
    · rename_i h8
      simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
      have h₁ := List.all_eq_true.mp high_ok _ h.2
      have h₂ : high 181 8 b 0 (rel X Y (run s t).pos) (run s t).dir = true := by
        rw [h.1,←Prod.eta (rel X Y (run s t).pos),h8]
        exact h₁
      have hwide : Wide (run s t) X Y b 0 := by
        intro r hr
        simpa [live] using hw r hr
      simp only [rel] at h8
      have hc := crossed (X:=X+8) (s:=s) (t:=t) (by omega) (by omega)
      exact high_sound h₂ hwide (by omega) ht he
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hu,hy⟩ := h.1
    have hf : Frame (rel X Y (run s t).pos) := ⟨by omega,hu,hy⟩
    simp only [rel] at hu
    have ht' : t+1≤N := by
      by_cases ht0 : t=N
      · rw [ht0] at hu; omega
      · omega
    have link : Linked library X Y 0 0 (run s t) b (fun _ => False) :=
      ⟨.nil,fun _ _ hf => hf,fun r hr => by simpa using hw r hr⟩
    have link' := link.step hf (by simp)
    have hw' : Lone (run s (t+1)) X Y (b ^^^ 2^cell (rel X Y (run s t).pos)) :=
      fun r hr => by simpa using link'.board r hr
    have h' : solid f (b ^^^ 2^cell (rel X Y (run s t).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir=true := by
      simp only [run_succ,step,link.read hf (by simp),rel_move]
      exact h.2
    rcases ih h' hw' ht' with h|h
    · exact .inl h
    · exact .inr (h.weaken (by omega))

#print axioms high_ok
#print axioms high_sound
#print axioms solid_sound

end LangtonsAnt.FreshPieces.Seven
