/-!
A library lemma shaped like Mathlib's `Int.cast_negSucc` is a `move` lemma, so `norm_cast` uses it
right-to-left and reaches `Int.negSucc` from negative numerals. The final step writes numeral
`Int.negSucc` back as a negative numeral.
-/

structure B where
  val : Int

instance : IntCast B := ⟨B.mk⟩
instance : NatCast B := ⟨fun n => ⟨n⟩⟩
instance : Neg B := ⟨fun x => ⟨-x.val⟩⟩

@[norm_cast]
theorem B.cast_negSucc (n : Nat) : ((Int.negSucc n : Int) : B) = -((n + 1 : Nat) : B) := rfl

set_option linter.unusedVariables false

/--
trace: k : Int
h : ↑(-1) = ↑k
⊢ True
-/
#guard_msgs in
example (k : Int) (h : -((1 : Nat) : B) = (k : B)) : True := by
  norm_cast0 at h
  trace_state
  trivial

/--
trace: k : Int
h : ↑(-37) = ↑k
⊢ True
-/
#guard_msgs in
example (k : Int) (h : -((37 : Nat) : B) = (k : B)) : True := by
  norm_cast0 at h
  trace_state
  trivial

-- `Int.negSucc` with a variable is left alone.
/--
trace: n : Nat
k : Int
h : ↑(Int.negSucc n) = ↑k
⊢ True
-/
#guard_msgs in
example (n : Nat) (k : Int) (h : ((Int.negSucc n : Int) : B) = (k : B)) : True := by
  norm_cast0 at h
  trace_state
  trivial
