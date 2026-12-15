import RibbonThread

/-!
# Refining the continuation of a local exclusion check

If every branch accepted by one continuation is accepted by another,
the two possible hidden exits, either read at a visible site, and
the limited entry word all preserve that implication.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def Refines (p q : Visit) : Prop :=
  ∀ r u v d x y m, p r u v d x y m=true → q r u v d x y m=true

variable {b : Batch} {p q : Visit} {out : Finish} {r u v d x y m : Nat}

theorem Refines.take (h : Refines p q) (h' : takeStep p out r u v d x y m=true) :
    takeStep q out r u v d x y m=true := by
  rw [takeStep] at h' ⊢
  cases he : Nat.beq m 0 <;> rw [he] at h'
  · simp only [Bool.cond_false] at h' ⊢
    cases h0 : Nat.beq d 0 <;> rw [h0] at h'
    · cases h2 : Nat.beq d 2 <;> rw [h2] at h'
      · cases h1 : Nat.beq d 1 <;> rw [h1] at h'
        · cases hv : Nat.beq v 0 <;> rw [hv] at h'
          · exact h _ _ _ _ _ _ _ h'
          exact h'
        exact h _ _ _ _ _ _ _ h'
      exact h _ _ _ _ _ _ _ h'
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h').imp_right (h _ _ _ _ _ _ _))
  rfl

private theorem every_imp {n : Nat} {a c : Nat → Bool} (h : ∀ k, a k=true → c k=true)
    (he : every n a=true) : every n c=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every,Bool.and_eq_true] at he ⊢
    exact ⟨h _ he.1,ih he.2⟩

private theorem byTwo_imp {lo hi : Nat} {a c : Nat → Bool} (h : ∀ k, a k=true → c k=true)
    (he : byTwo lo hi a=true) : byTwo lo hi c=true :=
  every_imp (fun _ => h _) he

theorem Refines.forked (h : Refines p q) (h' : fork b p out r u v d x y m=true) :
    fork b q out r u v d x y m=true := by
  rw [fork,Bool.or_eq_true] at h' ⊢
  apply h'.imp_right
  intro ht
  cases he : hidden b u v <;> rw [he] at ht
  · rw [Bool.cond_false,Bool.and_eq_true] at ht ⊢
    exact ⟨h.take ht.1,h.take ht.2⟩
  rw [Bool.cond_true,Bool.and_eq_true] at ht ⊢
  constructor
  · have hs := ht.1
    rw [backX,Bool.or_eq_true] at hs ⊢
    exact hs.imp_right (byTwo_imp (fun _ => h _ _ _ _ _ _ _))
  refine byTwo_imp ?_ ht.2
  intro k hk
  rw [Bool.or_eq_true] at hk ⊢
  apply hk.imp_right
  intro hm
  cases he : Nat.beq b.H 0 <;> rw [he] at hm
  · exact h _ _ _ _ _ _ _ hm
  exact hm

theorem Refines.insist (h : Refines p q) (b : Batch) (l : List Bool) :
    Refines (Paint.insist b p l) (Paint.insist b q l) := by
  induction l with
  | nil => exact h
  | cons c cs ih =>
    intro r u v d x y m hh
    rw [Paint.insist] at hh ⊢
    exact ih.take hh

structure Job where
  r : Nat
  u : Nat
  v : Nat
  d : Nat
  x : Nat
  y : Nat
  m : Nat

def matchesJob (j : Job) (r u v d x y m : Nat) :=
  Nat.beq j.r r && Nat.beq j.u u && Nat.beq j.v v && Nat.beq j.d d &&
  Nat.beq j.x x && Nat.beq j.y y && Nat.beq j.m m

def found (l : List Job) (next : Visit) (r u v d x y m : Nat) : Bool :=
  l.any (fun j => matchesJob j r u v d x y m) || next r u v d x y m

def Proven (b : Batch) (out : Finish) (f : Nat) (j : Job) : Prop :=
  scan b out f j.r j.u j.v j.d j.x j.y j.m=true

inductive Saved (b : Batch) (out : Finish) (f : Nat) : List Job → Prop where
  | nil : Saved b out f []
  | cons {j l} (head : Proven b out f j) (tail : Saved b out f l) : Saved b out f (j::l)

variable {f : Nat} {jobs : List Job} {j : Job}

theorem Saved.good (h : Saved b out f jobs) :
    Refines (found jobs (scan b out f)) (scan b out f) := by
  intro r u v d x y m ht
  induction h with
  | nil => simpa only [found,List.any_nil,Bool.false_or] using ht
  | @cons j l hj _ ih =>
    rw [found,List.any_cons,Bool.or_assoc,Bool.or_eq_true] at ht
    rcases ht with hm|ht
    · simp only [matchesJob,Bool.and_eq_true,Nat.beq_eq] at hm
      obtain ⟨⟨⟨⟨⟨⟨hr,hu⟩,hv⟩,hd⟩,hx⟩,hy⟩,hm⟩ := hm
      subst r;subst u;subst v;subst d;subst x;subst y;subst m
      exact hj
    exact ih ht

theorem combine (h : Saved b out f jobs)
    (hit : fork b (found jobs (scan b out f)) out j.r j.u j.v j.d j.x j.y j.m=true) :
    Proven b out (f+1) j :=
  h.good.forked hit

def rest (b : Batch) := duration b.a-(gap b.a+4)+1

def kickoff (b : Batch) (out : Finish) (jobs : List Job) (D m : Nat) (c : Bool) :=
  insist b (found jobs (scan b out (rest b))) (prefixWord b.a c) (duration b.a) 1 D 0 0 0 m

theorem begin (h : Saved b out (rest b) jobs) {D : Nat}
    (h₀ : kickoff b out jobs D m false=true)
    (h₁ : (!b.a || kickoff b out jobs D m true)=true) : plate b out D m=true := by
  rw [plate,Bool.and_eq_true]
  refine ⟨h.good.insist _ _ _ _ _ _ _ _ _ h₀,?_⟩
  rw [Bool.or_eq_true] at h₁ ⊢
  exact h₁.imp_right (h.good.insist _ _ _ _ _ _ _ _ _)

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Refines.forked
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Saved.good
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.combine
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.begin
