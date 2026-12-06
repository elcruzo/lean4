import Lean.Meta.Tactic.NormCast

/-!
An explicit label in `@[norm_cast elim]`, `@[norm_cast move]` or `@[norm_cast squash]` overrides
the label that `norm_cast` infers from the shape of the lemma.

All lemmas below have the shape of Mathlib's `Int.cast_negSucc`: one coercion at the head of the
LHS and a coercion inside the RHS, so the inferred label is `move`. A `move` lemma is also used
right-to-left when `norm_cast` moves casts up, which turns `-↑(n + 1)` into `↑(Int.negSucc n)`.
-/

open Lean Meta NormCast

set_option linter.unusedVariables false

structure A where
  val : Int

instance : IntCast A := ⟨A.mk⟩
instance : NatCast A := ⟨fun n => ⟨n⟩⟩
instance : Neg A := ⟨fun x => ⟨-x.val⟩⟩

theorem A.cast_negSucc_inferred (n : Nat) : ((Int.negSucc n : Int) : A) = -((n + 1 : Nat) : A) :=
  rfl
theorem A.cast_negSucc_elim (n : Nat) : ((Int.negSucc n : Int) : A) = -((n + 1 : Nat) : A) := rfl
theorem A.cast_negSucc_move (n : Nat) : ((Int.negSucc n : Int) : A) = -((n + 1 : Nat) : A) := rfl
theorem A.cast_negSucc_squash (n : Nat) : ((Int.negSucc n : Int) : A) = -((n + 1 : Nat) : A) :=
  rfl

attribute [norm_cast] A.cast_negSucc_inferred
attribute [norm_cast elim] A.cast_negSucc_elim
attribute [norm_cast move] A.cast_negSucc_move
attribute [norm_cast squash] A.cast_negSucc_squash

/-- Which `norm_cast` simp sets contain `n`, and in which direction. -/
def simpSetsOf (n : Name) : MetaM MessageData := do
  let up ← normCastExt.up.getTheorems
  let down ← normCastExt.down.getTheorems
  let squash ← normCastExt.squash.getTheorems
  let push ← pushCastExt.getTheorems
  let sets := [("up", up.isLemma (.decl n)), ("up←", up.isLemma (.decl n (inv := true))),
    ("down", down.isLemma (.decl n)), ("squash", squash.isLemma (.decl n)),
    ("push_cast", push.isLemma (.decl n))]
  return m!"{n}: {sets.filterMap fun (s, b) => if b then some s else none}"

/--
info: A.cast_negSucc_inferred: [up←, down, push_cast]
---
info: A.cast_negSucc_elim: [up]
---
info: A.cast_negSucc_move: [up←, down, push_cast]
---
info: A.cast_negSucc_squash: [down, squash, push_cast]
-/
#guard_msgs in
run_meta do
  for n in [``A.cast_negSucc_inferred, ``A.cast_negSucc_elim, ``A.cast_negSucc_move,
      ``A.cast_negSucc_squash] do
    logInfo (← simpSetsOf n)

/-!
The same thing seen through the tactic, on two copies of `A` with one lemma each.
(`norm_cast0` is `norm_cast` without the closing `try trivial`, which would close `True`.)
-/

structure B where
  val : Int

instance : IntCast B := ⟨B.mk⟩
instance : NatCast B := ⟨fun n => ⟨n⟩⟩
instance : Neg B := ⟨fun x => ⟨-x.val⟩⟩

@[norm_cast]
theorem B.cast_negSucc (n : Nat) : ((Int.negSucc n : Int) : B) = -((n + 1 : Nat) : B) := rfl

structure C where
  val : Int

instance : IntCast C := ⟨C.mk⟩
instance : NatCast C := ⟨fun n => ⟨n⟩⟩
instance : Neg C := ⟨fun x => ⟨-x.val⟩⟩

@[norm_cast squash]
theorem C.cast_negSucc (n : Nat) : ((Int.negSucc n : Int) : C) = -((n + 1 : Nat) : C) := rfl

/--
trace: n : Nat
k : Int
h : ↑(Int.negSucc n) = ↑k
⊢ True
-/
#guard_msgs in
example (n : Nat) (k : Int) (h : -((n + 1 : Nat) : B) = (k : B)) : True := by
  norm_cast0 at h
  trace_state
  trivial

/--
trace: n : Nat
k : Int
h : -↑(n + 1) = ↑k
⊢ True
-/
#guard_msgs in
example (n : Nat) (k : Int) (h : -((n + 1 : Nat) : C) = (k : C)) : True := by
  norm_cast0 at h
  trace_state
  trivial
