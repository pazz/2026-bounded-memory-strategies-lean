module

public import FMS.Defs.Applications.ParitySentence

/-! # Small examples for the exact parity, liminf and limsup sentences

One state, one action, one signal and two self-loop entries with rewards `0` and `1` (weights
`3 : 2`). With one mode the induced chain has one state, a BSCC carrying both priorities, so
the parity payoff is `0` (largest priority `1` is odd), the liminf payoff `0` and the limsup
payoff `1`. The examples pin the size and prefix of the generated sentences. -/

@[expose] public section

namespace FMS.FOR.ExFOR

private def twoLabelInput : GameInput 1 1 1 1 2 2 where
  precision := 2
  initial := 0
  initialSignal := fun _ => 0
  reward := fun r => .binary (r.val : ℚ)
  entry := fun t => ⟨0, fun _ => 0, fun _ => t, fun _ => 0, 0,
    .positive (if t = 0 then 3 else 2) 2⟩

example : twoLabelInput.priority 0 = 0 ∧ twoLabelInput.priority 1 = 1 := by decide +kernel

example : (twoLabelInput.parityNashSentence (fun _ => 1) (.binary 0) (.binary 0)).altDepth = 2 := by
  decide +kernel

example : (twoLabelInput.parityNashSentence (fun _ => 1) (.binary 0) (.binary 0)).size = 2691 := by
  decide +kernel

example : (twoLabelInput.liminfNashSentence (fun _ => 1) (.binary 0) (.binary 0)).size = 3000 := by
  decide +kernel

/-- A zero memory bound gives the false sentence `∃⁰ ∀⁰ false`, as in §6. -/
example : twoLabelInput.parityNashSentence (fun _ => 0) (.binary 0) (.binary 0) =
    existsForall (e := 0) (u := 0) .falsity := by
  simp [GameInput.tailNashSentence, GameInput.nashSentenceWith]

end FMS.FOR.ExFOR

end
