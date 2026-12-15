import QuillWindow

/-!
# Exact fixed-horizon continuation tests need exponentially many summaries

Even the restricted domain of simple 4n-letter histories of exact
active price 2n suffices. Neither the summaries nor the answers are
required to be computable. The accepted continuation is legal at
cap C, whereas the rejected one is illegal on every board.
-/
namespace LangtonsAnt.Pigment.Quill
open Calyx
set_option maxHeartbeats 1000000
variable {xs ys : List Bool} {n C : Nat} {α : Type}

theorem disagree (e : xs.length=ys.length) (ne : xs≠ys) :
    ∃ (l : List Bool) (b c : Bool) (r t : List Bool),
      xs=l++b::r ∧ ys=l++c::t ∧ b≠c ∧ r.length=t.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> contradiction
  | cons b xs ih =>
    cases ys with
    | nil => simp at e
    | cons c ys =>
      have a : xs.length=ys.length := by simpa using e
      by_cases h : b=c
      · subst c
        obtain ⟨l,u,v,r,t,f,g,k,p⟩ := ih a (fun eq => ne (congrArg (b::·) eq))
        exact ⟨b::l,u,v,r,t,congrArg (b::·) f,congrArg (b::·) g,k,p⟩
      exact ⟨[],b,c,xs,ys,rfl,rfl,h,a⟩

def Ready (n : Nat) (xs : List Bool) :=
  xs.length=4*n ∧ Real xs ∧ Prism.span xs=4*n ∧ Prism.dark xs=2*n

theorem ready (e : xs.length=n) : Ready n (write xs) := by
  subst n
  exact ⟨write_len _,writer _,same_price _⟩

def May (n C : Nat) (xs : List Bool) :=
  xs∈Gloss.dictionary (8*n+10) C

theorem may_real (h : May n C xs) : Real xs := by
  have a := (Gloss.sound h).1
  have v : xs.length=8*n+10 := by rw [←a];simp [Ledger.tape]
  unfold Real;rw [v]
  exact Prism.tree_iff.mpr ⟨_,a⟩

theorem separate (w : 4*n+6≤C) (a : xs.length=n) (b : ys.length=n) (d : xs≠ys) :
    ∃ zs : List Bool, zs.length=4*n+10 ∧
      ¬(May n C (write xs++zs) ↔ May n C (write ys++zs)) := by
  obtain ⟨l,x,y,r,t,rfl,rfl,k,e⟩ := disagree (a.trans b.symm) d
  cases x <;> cases y <;> try contradiction
  · obtain ⟨zs,f,g,v⟩ := distinguish l r t e a w
    exact ⟨zs,f,fun h => v (may_real (h.mp g))⟩
  obtain ⟨zs,f,g,v⟩ := distinguish l t r e.symm b w
  exact ⟨zs,f,fun h => v (may_real (h.mpr g))⟩

def Sufficient (n C : Nat) (key : List Bool → α) :=
  ∀ xs ys, Ready n xs → Ready n ys → key xs=key ys →
    ∀ zs : List Bool, zs.length=4*n+10 → (May n C (xs++zs) ↔ May n C (ys++zs))

theorem injective {key : List Bool → α} (ok : Sufficient n C key)
    (w : 4*n+6≤C) (a : xs.length=n) (b : ys.length=n)
    (e : key (write xs)=key (write ys)) : xs=ys := by
  by_cases d : xs=ys
  · exact d
  obtain ⟨zs,h,f⟩ := separate w a b d
  exact (f (ok _ _ (ready a) (ready b) e zs h)).elim

def pack (n : Nat) (key : List Bool → α) :=
  (Gloss.book (fun _ => false) n n).map (fun xs => key (write xs))

theorem distinct {key : List Bool → α} (ok : Sufficient n C key) (w : 4*n+6≤C) :
    (pack n key).Nodup := by
  apply List.pairwise_map.mpr
  apply (Gloss.nodup _ n n).imp_of_mem
  intro xs ys x y ne e
  exact ne (injective ok w (Gloss.width x) (Gloss.width y) e)

theorem count (n : Nat) (key : List Bool → α) : (pack n key).length=2^n := by
  rw [pack,List.length_map,Gloss.length,Gloss.full (Nat.le_refl _)]

theorem states {key : List Bool → α} (ok : Sufficient n C key)
    (w : 4*n+6≤C) (pool : List α) (cover : ∀ xs, Ready n xs → key xs∈pool) :
    2^n≤pool.length := by
  rw [←count n key]
  apply (distinct ok w).length_le_of_subset
  intro z h
  obtain ⟨xs,v,rfl⟩ := List.mem_map.mp h
  exact cover _ (ready (Gloss.width v))

#print axioms ready
#print axioms separate
#print axioms injective
#print axioms distinct
#print axioms count
#print axioms states
end LangtonsAnt.Pigment.Quill
